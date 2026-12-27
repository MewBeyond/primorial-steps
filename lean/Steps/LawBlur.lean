import Steps.LawBump

/-! Concentrating the integrable nonnegative kernel around the evaluation point. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

def blur (D : ℝ → ℝ) (c x : ℝ) :=
  ∫ v : ℝ, D (x - v/c) * bump v

def outer (B h c v : ℝ) := if h < |v/c| then (2*B)*bump v else 0

lemma meas_outer (B h c : ℝ) : Measurable (outer B h c) := by
  unfold outer
  exact Measurable.ite (measurableSet_lt measurable_const
    (show Measurable (fun v : ℝ => |v/c|) from (Continuous.measurable (by fun_prop))))
    (measurable_const.mul continuous_bump.measurable) measurable_const

lemma bound_outer {B : ℝ} (hB : 0 ≤ B) (h c v : ℝ) :
    ‖outer B h c v‖ ≤ (2*B)*bump v := by
  have hp := mul_nonneg (show 0 ≤ 2*B by positivity) (bump_nn v)
  unfold outer
  split
  · exact (Real.norm_of_nonneg hp).le
  · simpa using hp

lemma int_outer {B : ℝ} (hB : 0 ≤ B) (h c : ℝ) : Integrable (outer B h c) :=
  (bump_int.const_mul (2*B)).mono' (meas_outer B h c).aestronglyMeasurable
    (Eventually.of_forall (bound_outer hB h c))

lemma outer_zero {B h : ℝ} (hB : 0 ≤ B) (hh : 0 < h) :
    Tendsto (fun c : ℝ => ∫ v : ℝ, outer B h c v) atTop (𝓝 0) := by
  have hl (v : ℝ) : Tendsto (fun c : ℝ => outer B h c v) atTop (𝓝 0) := by
    have hv : Tendsto (fun c : ℝ => v/c) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply tendsto_const_nhds.congr'
    filter_upwards [hv.abs.eventually (gt_mem_nhds (by simpa using hh : |(0:ℝ)| < h))]
      with c hc
    exact (if_neg (not_lt_of_ge (le_of_lt hc))).symm
  simpa using tendsto_integral_filter_of_dominated_convergence
    (F:=fun c => outer B h c) (f:=fun _ => (0:ℝ)) (fun v => (2*B)*bump v)
    (Eventually.of_forall fun c => (meas_outer B h c).aestronglyMeasurable)
    (Eventually.of_forall fun c => Eventually.of_forall (bound_outer hB h c))
    (bump_int.const_mul (2*B)) (Eventually.of_forall hl)

def Narrow (D : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ ∀ x y : ℝ, 0 < x →
    x ≤ y → y ≤ x + 2*h → D x ≤ D y + ε

def Vanish (D : ℝ → ℝ) :=
  ∀ c : ℝ, 0 < c → Tendsto (blur D c) atTop (𝓝 0)

lemma blur_int {D : ℝ → ℝ} {B : ℝ} (hm : Measurable D) (hb : ∀ x, |D x| ≤ B)
    (c x : ℝ) : Integrable (fun v => D (x - v/c) * bump v) := by
  apply (bump_int.const_mul B).mono'
    ((hm.comp (measurable_const.sub (measurable_id.div_const c))).mul
      continuous_bump.measurable).aestronglyMeasurable
  refine Eventually.of_forall fun v => ?_
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (bump_nn v)]
  exact mul_le_mul_of_nonneg_right (hb _) (bump_nn v)

end

end Steps.PrimeLaw
