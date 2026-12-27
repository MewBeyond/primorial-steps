import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! An explicit compactly supported Fourier weight and its real kernel. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

def wave (x : ℝ) := Complex.exp (x*I)

@[simp] lemma norm_wave (x : ℝ) : ‖wave x‖ = 1 := by
  simp [wave,Complex.norm_exp]

lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  rw [wave,ofReal_add,add_mul,exp_add]
  rfl

@[fun_prop] lemma continuous_wave : Continuous wave := by unfold wave; fun_prop

lemma lift_deriv (t : ℝ) : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := by
  simpa only [ofReal_one] using (hasDerivAt_id' t).ofReal_comp

lemma wave_deriv (x t : ℝ) :
    HasDerivAt (fun u : ℝ => wave (u*x)) (wave (t*x) * (x*I)) t := by
  simp only [wave,ofReal_mul]
  simpa only [one_mul] using
    (((lift_deriv t).mul_const (x:ℂ)).mul_const I).cexp

def half (x : ℝ) := ∫ t : ℝ in Set.Ioc 0 1, (1-(t:ℂ))*wave (t*x)
def bump (x : ℝ) := (half x).re

lemma continuous_half : Continuous half := by
  have h : Continuous (fun p : ℝ × ℝ => (1-(p.2:ℂ))*wave (p.2*p.1)) := by fun_prop
  have h' : Continuous (fun x : ℝ => ∫ t in (0:ℝ)..1, (1-(t:ℂ))*wave (t*x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun x t : ℝ => (1-(t:ℂ))*wave (t*x)) h 0 1
  simpa only [half,intervalIntegral.integral_of_le zero_le_one] using h'

@[fun_prop] lemma continuous_bump : Continuous bump := continuous_re.comp continuous_half

lemma half_value {x : ℝ} (hx : x ≠ 0) :
    half x = -(1/(x*I)) + (wave x - 1) / (x*I)^2 := by
  let c : ℂ := x*I
  have hc : c ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hx) I_ne_zero
  let F := fun t : ℝ => (1-(t:ℂ))*wave (t*x)/c + wave (t*x)/c^2
  have hd (t : ℝ) : HasDerivAt F ((1-(t:ℂ))*wave (t*x)) t := by
    have hv := wave_deriv x t
    change HasDerivAt _ (wave (t*x)*c) t at hv
    convert (((((lift_deriv t).const_sub 1).mul hv).div_const c).add
      (hv.div_const (c^2))) using 1
    field_simp
    ring
  rw [half,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F,c,wave]
  ring

lemma bump_value {x : ℝ} (hx : x ≠ 0) :
    bump x = (1-Real.cos x)/x^2 := by
  rw [bump,half_value hx,mul_pow,I_sq,mul_neg_one,← ofReal_pow,div_neg,
    add_re,neg_re,neg_re,div_ofReal_re,sub_re,one_re,wave,exp_ofReal_mul_I_re]
  rw [← div_div,div_I]
  simp only [neg_re,mul_re,I_re,I_im,div_ofReal_im,one_im]
  ring

end

end Steps.PrimeLaw
