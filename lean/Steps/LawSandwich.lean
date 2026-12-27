import Steps.LawBlur

/-! Two shifted kernels bound the central value from opposite sides. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

lemma separated {B h c ε : ℝ} (hp : 0 ≤ B) (he : 0 ≤ ε)
    {F G : ℝ → ℝ} (hf : Integrable (fun v => F v * bump v))
    (hg : Integrable (fun v => G v * bump v))
    (hB : ∀ v, |F v| ≤ B ∧ |G v| ≤ B)
    (hr : ∀ v, |v/c| ≤ h → F v ≤ G v + ε) :
    (∫ v : ℝ, F v * bump v) ≤
      (∫ v : ℝ, G v * bump v) + ε * (∫ v : ℝ, bump v) + ∫ v : ℝ, outer B h c v := by
  have hh := bump_int.const_mul ε
  have hh' : Integrable (fun v => G v*bump v + ε*bump v) := hg.add hh
  rw [← integral_const_mul,← integral_add hg hh,
    ← integral_add hh' (int_outer hp h c)]
  apply integral_mono hf ((hg.add hh).add (int_outer hp h c))
  intro v
  dsimp only [Pi.add_apply,outer]
  split
  next hv =>
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hB v).1).2,
      (abs_le.mp (hB v).2).1]) (bump_nn _)
  next hv =>
    rw [add_zero,← add_mul]
    exact mul_le_mul_of_nonneg_right (hr v (le_of_not_gt hv)) (bump_nn _)

theorem unblur {D : ℝ → ℝ} {B : ℝ} (hm : Measurable D) (hB : ∀ x, |D x| ≤ B)
    (hd : Narrow D) (hv : Vanish D) : Tendsto D atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨h,hh,hs⟩ := hd (ε/4) (by positivity)
  have hp := (abs_nonneg _).trans (hB 0)
  let M := ∫ v : ℝ, bump v
  have hM : 0 < M := bump_pos
  have hk : 0 < ε/4*M := by positivity
  obtain ⟨c,hc,ht⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((outer_zero hp hh).eventually (gt_mem_nhds hk))).exists
  have hu := Metric.tendsto_nhds.mp (hv c hc) _ hk
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  filter_upwards [eventually_ge_atTop (N+h),eventually_gt_atTop (2*h)] with x hx hx'
  have hb : Integrable (fun v : ℝ => D x*bump v) := bump_int.const_mul _
  have ha := separated (h:=h) (c:=c) hp (show 0 ≤ ε/4 by positivity)
    hb (blur_int hm hB c (x+h)) (fun _ => ⟨hB _,hB _⟩)
    (fun v hv => hs _ _ (by linarith) (by linarith [(abs_le.mp hv).2])
      (by linarith [(abs_le.mp hv).1]))
  have hl := separated (h:=h) (c:=c) hp (show 0 ≤ ε/4 by positivity)
    (blur_int hm hB c (x-h)) hb (fun _ => ⟨hB _,hB _⟩)
    (fun v hv => hs _ _ (by linarith [(abs_le.mp hv).2]) (by linarith [(abs_le.mp hv).1])
      (by linarith [(abs_le.mp hv).2]))
  rw [integral_const_mul] at ha
  rw [integral_const_mul] at hl
  have hu₁ := hN (x+h) (by linarith)
  have hu₂ := hN (x-h) (by linarith)
  rw [Real.dist_eq,sub_zero,abs_lt] at hu₁ hu₂ ⊢
  unfold blur at hu₁ hu₂
  change (∫ v : ℝ, outer B h c v) < ε/4*M at ht
  dsimp only [M] at ht hu₁ hu₂ hM
  constructor <;> apply lt_of_mul_lt_mul_right _ hM.le <;> nlinarith

end

end Steps.PrimeLaw
