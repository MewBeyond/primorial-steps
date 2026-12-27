import Steps.MeshIntegral

/-! The two residual constant terms cancel when subtracting sampled integer endpoints. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


def remainderAt (v : ℕ → ℂ) (μ : ℂ) (n : ℕ) := pref v n - μ*n

def jump (F : ℂ → ℂ) (n : ℕ) (s : ℂ) := delta n s * F s

variable {σ : ℝ} {F : ℂ → ℂ} {v : ℕ → ℂ} {μ : ℂ} {n m : ℕ}

lemma window_jump (h : Window σ F v μ) (hl : 1/2 < σ) (hu : σ ≤ 3) (hn : 0 < n) :
    VerticalIntegrable (jump F n) σ ∧
    vertical σ (jump F n) = remainderAt v μ n + μ/2 := by
  obtain ⟨h₀,e₀⟩ := shifted_window h hl hu hn
  obtain ⟨h₁,e₁⟩ := shifted_window h hl hu (Nat.succ_pos n)
  have he : jump F n = fun s =>
      Steps.Contour.weight (n+1:ℕ) s * F s - Steps.Contour.weight n s * F s := by
    funext s
    rw [jump,delta,sub_mul,Nat.cast_succ]
  rw [he,vertical_sub h₁ h₀,e₁,e₀,finite_difference,remainderAt]
  exact ⟨Integrable.sub h₁ h₀,rfl⟩

def sampleAt (F : ℂ → ℂ) (σ : ℝ) (n m : ℕ) (t : ℝ) :=
  multiplier F σ t * polePacket n m (ray σ t)

lemma sample_eval (F : ℂ → ℂ) (hl : 1/2 < σ) (n m : ℕ) :
    sampleAt F σ n m = fun t => jump F n (ray σ t) - jump F m (ray σ t) := by
  funext t
  have hs := re_ne (s:=ray σ t) (by rw [ray_re]; linarith)
  rw [sampleAt,multiplier,polePacket,← mul_assoc,div_mul_cancel₀ _ hs,jump,jump]
  ring

lemma window_sample (h : Window σ F v μ) (hl : 1/2 < σ) (hu : σ ≤ 3)
    (hn : 0 < n) (hm : 0 < m) :
    Integrable (sampleAt F σ n m) ∧
    unitFactor * (∫ t, sampleAt F σ n m t) = remainderAt v μ n - remainderAt v μ m := by
  obtain ⟨h₁,e₁⟩ := window_jump h hl hu hn
  obtain ⟨h₂,e₂⟩ := window_jump h hl hu hm
  rw [sample_eval _ hl]
  refine ⟨Integrable.sub h₁ h₂,?_⟩
  change vertical σ (fun s => jump F n s - jump F m s) = _
  rw [vertical_sub h₁ h₂,e₁,e₂,add_sub_add_right_eq_sub]


end

end Steps.Sampling
