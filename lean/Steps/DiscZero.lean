import Steps.EtaIdentity
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! An elementary disk of nonvanishing for the regularized zeta function. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open DirichletCharacter

def regZeta := LFunctionTrivChar₁ 1

lemma reg_entire : Differentiable ℂ regZeta := differentiable_LFunctionTrivChar₁ 1

lemma reg_one : regZeta 1 = 1 := by
  simp [regZeta,LFunctionTrivChar₁]

lemma reg_eq {s : ℂ} (hs : s ≠ 1) : regZeta s = (s-1)*riemannZeta s := by
  simp [regZeta,LFunctionTrivChar₁,LFunctionTrivChar,hs]

lemma reg_deriv {s : ℂ} (hs : s ≠ 1) :
    deriv regZeta s = (s-1)*deriv riemannZeta s + riemannZeta s := by
  simpa only [regZeta,LFunctionTrivChar,LFunction_modOne_eq] using
    deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs

lemma center_in : centerPoint ∈ disc :=
  Metric.mem_ball_self (by norm_num)

lemma center_re : 1 < centerPoint.re := by norm_num [centerPoint]

lemma disc_open : IsOpen disc := Metric.isOpen_ball

lemma disc_nonzero {s : ℂ} (hs : s ∈ disc) : regZeta s ≠ 0 := by
  by_cases he : s = 1
  · simp [he,reg_one]
  let F := fun z : ℂ => 1-2*(2:ℂ)^(-z)
  have hf : Differentiable ℂ F := by
    intro z
    exact (differentiableAt_const _).sub ((differentiableAt_const _).mul
      (differentiableAt_id.neg.const_cpow (Or.inl (by norm_num : (2:ℂ) ≠ 0))))
  have ha : AnalyticOnNhd ℂ (fun z => F z * regZeta z) disc :=
    (hf.mul reg_entire).differentiableOn.analyticOnNhd disc_open
  have hb : AnalyticOnNhd ℂ (fun z => (z-1)*alternate z) disc := by
    apply DifferentiableOn.analyticOnNhd _ disc_open
    intro z hz
    exact ((differentiableAt_id.sub_const _).mul
      ((differentiableAt_const _).sub (transform_diff even_moment
        (disc_geometry hz).1))).differentiableWithinAt
  have hid : (fun z => F z * regZeta z) =ᶠ[𝓝 centerPoint] (fun z => (z-1)*alternate z) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds center_re)]
      with z hz
    have hz' : 1 < z.re := hz
    have hz1 : z ≠ 1 := fun h => by simp [h] at hz'
    dsimp [F]
    rw [reg_eq hz1,alternate_zeta hz']
    ring
  have hr : F s * regZeta s = (s-1)*alternate s :=
    ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball _ _).isPreconnected center_in hid hs
  intro h
  rw [h,mul_zero] at hr
  exact (mul_ne_zero (sub_ne_zero.mpr he) (alternate_nonzero hs)) hr.symm

end

end Steps.Inverse
