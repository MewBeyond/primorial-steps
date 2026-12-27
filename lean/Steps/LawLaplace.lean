import Steps.LawScale
import Steps.LawBoundary
import Mathlib.NumberTheory.LSeries.SumCoeff

/-! Abel summation in the logarithmic variable. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Asymptotics

lemma exp_image : Real.exp '' Set.Ioi (0:ℝ) = Set.Ioi 1 := by
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact Real.one_lt_exp_iff.mpr hu
  · intro ht
    exact ⟨Real.log t,Real.log_pos ht,Real.exp_log (zero_lt_one.trans ht)⟩

lemma exp_power (x : ℝ) (s : ℂ) : (Real.exp x : ℂ)^s = Complex.exp (x*s) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← ofReal_log (Real.exp_pos _).le,Real.log_exp]

variable {f : ℕ → ℝ} {C : ℝ}

lemma log_laplace (hf : ∀ n, 0 ≤ f n) (hu : ∀ n, partialSum f n ≤ C*n)
    {z : ℂ} (hz : 0 < z.re) :
    LSeries (fun n => (f n:ℂ)) (1+z) = (1+z) *
      ∫ u in Set.Ioi (0:ℝ), (profile f u:ℂ)*exp (-z*u) := by
  have ho : (fun n => partialSum f n) =O[atTop] fun n : ℕ => (n:ℝ)^(1:ℝ) := by
    refine isBigO_iff.mpr ⟨C,Eventually.of_forall fun n => ?_⟩
    have hn : 0 ≤ partialSum f n := Finset.sum_nonneg fun i _ => hf i
    rw [Real.norm_of_nonneg hn,Real.rpow_one,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hu n
  rw [LSeries_eq_mul_integral_of_nonneg f (r:=1) zero_le_one
    (by simpa using hz : 1 < (1+z).re) ho hf,← exp_image,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
      Real.exp_injective.injOn]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos u),Complex.real_smul,profile,partialSum,
    ofReal_mul,ofReal_sum,exp_power,ofReal_exp,ofReal_exp,ofReal_neg]
  rw [mul_left_comm,← Complex.exp_add,mul_assoc _ (exp (-(u:ℂ))),← exp_add]
  congr 2
  ring

lemma profile_int (hf : ∀ n, 0 ≤ f n) (hc : 0 ≤ C) (hu : ∀ n, partialSum f n ≤ C*n)
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u => (profile f u:ℂ)*exp (-z*u)) (Set.Ioi (0:ℝ)) := by
  have hi := integrableOn_exp_mul_complex_Ioi (show (-z).re < 0 by simpa using hz) 0
  refine (hi.norm.const_mul C).mono'
    (((Complex.measurable_ofReal.comp (meas_profile f)).mul
      (Continuous.measurable (by fun_prop))).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun u => ?_
  obtain ⟨h1,h2⟩ := profile_le hf hc hu u
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h1]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

end

end Steps.PrimeLaw
