import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The Mellin transform of a piecewise linear cutoff. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

def ramp (x : ℝ) : ℂ := ↑(max (1-x) 0)

lemma ramp_cont : Continuous ramp :=
  continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)

def denom (s : ℂ) := 1 / (s*(s+1))

lemma re_ne {s : ℂ} (h : 0 < s.re) : s ≠ 0 := fun e => by simp [e] at h

lemma re_add_ne {s : ℂ} (h : 0 < s.re) : s+1 ≠ 0 := by
  apply re_ne
  simp
  linarith

lemma ramp_integrand {s : ℂ} (hs : 0 < s.re) :
    (fun x : ℝ => (x:ℂ)^(s-1) • ramp x) =
    (Set.Iic (1:ℝ)).indicator (fun x : ℝ => (x:ℂ)^(s-1) - (x:ℂ)^s) := by
  funext x
  by_cases hx : x ≤ 1
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx),ramp,max_eq_left (sub_nonneg.mpr hx),
      ofReal_sub,ofReal_one,smul_eq_mul]
    by_cases hz : x = 0
    · subst x
      simp [Complex.zero_cpow (re_ne hs)]
    rw [mul_sub,mul_one,Complex.cpow_sub _ _ (ofReal_ne_zero.mpr hz),
      Complex.cpow_one,div_mul_cancel₀ _ (ofReal_ne_zero.mpr hz)]
  rw [Set.indicator_of_notMem (show x ∉ Set.Iic 1 from hx),ramp,
    max_eq_right (by linarith : 1-x ≤ 0)]
  simp

lemma ramp_mellin {s : ℂ} (hs : 0 < s.re) : HasMellin ramp s (denom s) := by
  have h : -1 < (s-1).re := by simp; linarith
  have h' : -1 < s.re := by linarith
  have hi := intervalIntegral.intervalIntegrable_cpow' (a:=0) (b:=1) h
  have hj := intervalIntegral.intervalIntegrable_cpow' (a:=0) (b:=1) h'
  constructor
  · rw [MellinConvergent,ramp_integrand hs,IntegrableOn,integrable_indicator_iff measurableSet_Iic,
      IntegrableOn,Measure.restrict_restrict measurableSet_Iic,Set.inter_comm]
    exact (hi.sub hj).1
  · rw [mellin,ramp_integrand hs,setIntegral_indicator measurableSet_Iic]
    change (∫ x : ℝ in Set.Ioc 0 1, (x:ℂ)^(s-1) - (x:ℂ)^s) = _
    rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_sub hi hj,
      integral_cpow (Or.inl h),integral_cpow (Or.inl h'),sub_add_cancel,ofReal_one,ofReal_zero,
      Complex.one_cpow,Complex.one_cpow,Complex.zero_cpow (re_ne hs),
      Complex.zero_cpow (re_add_ne hs),denom]
    have hu := re_ne hs
    have hv := re_add_ne hs
    field_simp
    ring

end

end Steps.Contour
