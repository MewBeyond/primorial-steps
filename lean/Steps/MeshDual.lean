import Steps.MeshJump

/-! Dualize the absolute values before applying a single vertical estimate. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


def align (z : ℂ) := conj z / (‖z‖:ℂ)

lemma align_norm (z : ℂ) : ‖align z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz,align]
  rw [align,norm_div,norm_conj,norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

lemma align_mul (z : ℂ) : align z * z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [align,div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,ofReal_pow,sq,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

variable {N : ℕ} {σ K e : ℝ} {x y : ℕ → ℕ} {F : ℂ → ℂ} {v : ℕ → ℂ} {μ : ℂ}

lemma Grid.dual (h : Grid N K e x y) (hN : 0 < N)
    (hw : Window σ F v μ) (hl : 1/2 < σ) (hu : σ ≤ 3) (c : ℕ → ℂ) :
    unitFactor * (∫ t, multiplier F σ t * blend (testField N σ x y c) t) =
      ∑ i ∈ blocks N, c i * (remainderAt v μ (x i) - remainderAt v μ (y i)) := by
  have hv (i) (hi : i ∈ blocks N) := window_sample hw hl hu
    ((h.1 i hi).1.pos hN) ((h.1 i hi).2.1.pos hN)
  have he (t : ℝ) : multiplier F σ t * blend (testField N σ x y c) t =
      ∑ i ∈ blocks N, c i * sampleAt F σ (x i) (y i) t := by
    rw [h.as_sum hN (by linarith),mul_sum]
    exact sum_congr rfl fun _ _ => by rw [sampleAt,mul_left_comm]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i hi => (hv i hi).1.const_mul (c i)),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_const_mul,mul_left_comm,(hv i hi).2]

lemma Grid.dual_norm (h : Grid N K e x y) (hN : 0 < N)
    (hw : Window σ F v μ) (hl : 1/2 < σ) (hu : σ ≤ 3) :
    ∃ c : ℕ → ℂ, (∀ i ∈ blocks N, ‖c i‖ ≤ 1) ∧
    (∑ i ∈ blocks N, ‖remainderAt v μ (x i) - remainderAt v μ (y i)‖) =
      ‖unitFactor‖ * ‖∫ t, multiplier F σ t * blend (testField N σ x y c) t‖ := by
  refine ⟨fun i => align (remainderAt v μ (x i) - remainderAt v μ (y i)),
    fun _ _ => align_norm _,?_⟩
  rw [← norm_mul,h.dual hN hw hl hu]
  simp only [align_mul,← ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg
    (fun _ _ => norm_nonneg _))]


end

end Steps.Sampling
