import Steps.MeshWeight

/-! The Fourier kernel changes by at most a constant times the relative displacement. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section

variable {η a : ℝ}

lemma dilation_mass (he : 0 < η) (ha : 0 < a) :
    (∫ t : ℝ, |density η (a*t)-density η t|) = |a⁻¹-1| * volumeW η := by
  have hi := density_int he
  have hj := (integrable_comp_mul_left_iff (density η) ha.ne').mpr hi
  rcases le_total a 1 with h|h
  · have hh (t : ℝ) : density η t ≤ density η (a*t) := by
      apply density_anti he
      rw [abs_mul,abs_of_pos ha]
      exact mul_le_of_le_one_left (abs_nonneg _) h
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (hh _))]
    rw [integral_sub hj hi,density_scaled η ha,
      abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ ha).mpr h)),sub_mul,one_mul,volumeW]
  · have hh (t : ℝ) : density η (a*t) ≤ density η t := by
      apply density_anti he
      rw [abs_mul,abs_of_pos ha]
      exact le_mul_of_one_le_left (abs_nonneg _) h
    simp_rw [abs_of_nonpos (sub_nonpos.mpr (hh _)),neg_sub]
    rw [integral_sub hi hj,density_scaled η ha,
      abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ h)),neg_sub,sub_mul,one_mul,volumeW]

lemma dilation (he : 0 < η) (ha : 0 < a) (x : ℝ) :
    ‖spectralWeight η x-a*spectralWeight η (a*x)‖ ≤ |1-a| * volumeW η := by
  have hi := (integrable_comp_mul_left_iff (oscillation η x) ha.ne').mpr (osc_int he x)
  have h : ‖(a:ℂ)⁻¹*spectralWeight η x-spectralWeight η (a*x)‖ ≤
      |a⁻¹-1| * volumeW η := by
    rw [← integral_scaled η x ha,← dilation_mass he ha,spectralWeight,← integral_sub hi (osc_int he _)]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
      (Eventually.of_forall fun t => ?_))
    dsimp only [oscillation]
    rw [show x*(a*t)=a*x*t by ring,← sub_mul,norm_mul,norm_wave,
      mul_one,← ofReal_sub,norm_real,Real.norm_eq_abs]
  have heq : a * |a⁻¹-1| = |1-a| := by
    calc
      _ = |a| * |a⁻¹-1| := by rw [abs_of_pos ha]
      _ = _ := by rw [← abs_mul,mul_sub,mul_inv_cancel₀ ha.ne',mul_one]
  have h₀ : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  calc
    _ = ‖(a:ℂ) * ((a:ℂ)⁻¹*spectralWeight η x-spectralWeight η (a*x))‖ := by
      rw [mul_sub,mul_inv_cancel_left₀ h₀]
    _ ≤ _ := by
      rw [norm_mul,norm_real,Real.norm_of_nonneg ha.le,← heq,mul_assoc]
      exact mul_le_mul_of_nonneg_left h ha.le

lemma relative_weight (he : 0 < η) {x y ε : ℝ}
    (hp : 0 ≤ ε) (h : |x-y| ≤ ε*|x|) :
    ‖spectralWeight η x - spectralWeight η y‖ ≤ 2 * ε * volumeW η := by
  have hm := volumeW_nn η
  by_cases hx : x = 0
  · subst x
    have : y = 0 := by simpa using h
    rw [this,sub_self,norm_zero]
    positivity
  rcases le_or_gt 1 ε with he'|he'
  · exact (norm_sub_le _ _).trans ((add_le_add (spectral_bound he x)
      (spectral_bound he y)).trans (by nlinarith))
  let r := y/x
  have hd : |1-r| ≤ ε := by
    rw [show 1-r = (x-y)/x by unfold r; field_simp,abs_div,div_le_iff₀ (abs_pos.mpr hx)]
    exact h
  have hr : 0 < r := by linarith [le_abs_self (1-r)]
  have hd' : ‖spectralWeight η x - r*spectralWeight η y‖ ≤ ε*volumeW η := by
    have hc := dilation he hr x
    rw [show r*x = y from div_mul_cancel₀ _ hx] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hd hm)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((r:ℂ)*spectralWeight η y) _).trans ?_
  rw [← sub_one_mul,norm_mul,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
    abs_sub_comm]
  exact (add_le_add hd' (mul_le_mul hd (spectral_bound he y) (norm_nonneg _) hp)).trans_eq
    (by ring)

end

end Steps.Sampling
