import Steps.LawPhase
import Steps.Vertical

/-! The real part is a positive integrable kernel. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Contour

lemma bump_zero : bump 0 = 1/2 := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => (u:ℂ) - (u:ℂ)^2/2) (1-(t:ℂ)) t := by
    convert (lift_deriv t).sub (((lift_deriv t).pow 2).div_const 2) using 1
    norm_num
  simp only [bump,half,mul_zero,wave,ofReal_zero,zero_mul,exp_zero,mul_one]
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

lemma bump_nn (x : ℝ) : 0 ≤ bump x := by
  by_cases hx : x = 0
  · rw [hx,bump_zero]
    norm_num
  rw [bump_value hx]
  exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)

lemma bump_int : Integrable bump := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Set.Icc (-1:ℝ) 1) continuous_bump.continuousOn
  refine ((decay (show (1:ℝ) < 2 by norm_num)).const_mul (8+4*|C|)).mono'
    continuous_bump.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.rpow_neg (ht_pos _).le,Real.rpow_two,← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (ht_pos _) _)]
  rcases le_total |x| 1 with hl|hl
  · have hu : height x ≤ 2 := by unfold height; linarith
    have hn := hC x (abs_le.mp hl)
    have h₀ := mul_le_mul (hn.trans (le_abs_self _))
      (pow_le_pow_left₀ (ht_pos x).le hu 2) (sq_nonneg _) (abs_nonneg C)
    linarith
  have hx : x ≠ 0 := abs_pos.mp (by linarith)
  have hu : height x ≤ 2*|x| := by unfold height; linarith
  have hv : height x ^ 2 ≤ 4*x^2 := by
    simpa only [mul_pow,sq_abs,show (2:ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (ht_pos x).le hu 2
  refine (mul_le_mul_of_nonneg_left hv (norm_nonneg (bump x))).trans ?_
  rw [Real.norm_of_nonneg (bump_nn x),bump_value hx,show
    (1-Real.cos x)/x^2*(4*x^2) = 4*(1-Real.cos x) by field_simp]
  linarith [Real.neg_one_le_cos x,abs_nonneg C]

lemma bump_pos : 0 < ∫ x : ℝ, bump x :=
  integral_pos_of_integrable_nonneg_nonzero continuous_bump bump_int bump_nn
    (show bump 0 ≠ 0 by rw [bump_zero]; norm_num)

end

end Steps.PrimeLaw
