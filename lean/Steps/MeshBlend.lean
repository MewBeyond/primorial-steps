import Steps.MeshJensen

/-! Interchanging the vertical and unit averages under a uniform envelope. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


def squareField (η : ℝ) (f : ℝ → ℝ → ℂ) (t u : ℝ) := density η t * ‖f t u‖^2

variable {η A B : ℝ} {f : ℝ → ℝ → ℂ}

lemma field_integrable (hη : 0 < η) (hf : Continuous (Function.uncurry f))
    (hB : ∀ t u, ‖f t u‖ ≤ B) :
    Integrable (Function.uncurry (squareField η f)) (volume.prod (volume.restrict Iu)) := by
  have hc : Continuous (Function.uncurry (squareField η f)) :=
    ((density_cont η).comp continuous_fst).mul (hf.norm.pow 2)
  have h : Integrable (fun _ : ℝ => B^2) (volume.restrict Iu) := unit_int continuous_const
  refine ((density_int hη).mul_prod h).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  dsimp only [Function.uncurry,squareField]
  have hp := density_pos η p.1
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB _ _) 2) hp.le

theorem blend_energy (hη : 0 < η) (hf : Continuous (Function.uncurry f))
    (hB : ∀ t u, ‖f t u‖ ≤ B) (ha : ∀ u, squareMass η (fun t => f t u) ≤ A) :
    Integrable (fun t => density η t * ‖blend f t‖^2) ∧ squareMass η (blend f) ≤ A := by
  have hi := field_integrable hη hf hB
  have hb (t) : density η t * ‖blend f t‖^2 ≤ ∫ u in Iu, squareField η f t u := by
    unfold squareField
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (unit_square (unit_slice hf t)) (density_pos _ _).le
  have hc := (density_cont η).mul ((blend_cont hf).norm.pow 2)
  have hj : Integrable (fun t => density η t * ‖blend f t‖^2) := by
    refine hi.integral_prod_left.mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (density_pos _ _).le (sq_nonneg _))]
    exact hb t
  refine ⟨hj,(integral_mono hj hi.integral_prod_left hb).trans ?_⟩
  change (∫ t, ∫ u in Iu, squareField η f t u) ≤ A
  rw [integral_integral_swap (f:=squareField η f) hi]
  exact (integral_mono hi.integral_prod_right (unit_int continuous_const) ha).trans_eq (unit_const A)


end

end Steps.Sampling
