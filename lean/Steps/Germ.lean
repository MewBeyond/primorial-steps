import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.LinearCombination

/-! Linear independence of finite families of complex powers as germs at zero. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def germ (u : Finset ℕ) (c : ℕ → ℂ) (s z : ℂ) : ℂ :=
  ∑ i ∈ u, c i * (1 + (i : ℂ)*z)^(-s)

lemma all_slit (u : Finset ℕ) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ i ∈ u, 1 + (i : ℂ)*z ∈ Complex.slitPlane := by
  rw [eventually_all_finset]
  intro i _
  have h : ContinuousAt (fun z : ℂ => 1 + (i : ℂ)*z) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.eventually_mem (by
    simp))

lemma germ_deriv (u : Finset ℕ) (c : ℕ → ℂ) (s z : ℂ)
    (hz : ∀ i ∈ u, 1 + (i : ℂ)*z ∈ Complex.slitPlane) :
    HasDerivAt (germ u c s)
      (∑ i ∈ u, c i * (-s * (1 + (i : ℂ)*z)^(-s-1) * (i : ℂ))) z := by
  unfold germ
  apply HasDerivAt.fun_sum
  intro i hi
  have d : HasDerivAt (fun x : ℂ => 1 + (i : ℂ)*x) (i : ℂ) z := by
    simpa using (((hasDerivAt_id' z).const_mul (i : ℂ)).const_add 1)
  exact (d.cpow_const (hz i hi)).const_mul (c i)

lemma germ_analytic (u : Finset ℕ) (c : ℕ → ℂ) (s : ℂ) :
    AnalyticAt ℂ (germ u c s) 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [all_slit u] with z hz
  exact (germ_deriv u c s z hz).differentiableAt

lemma remove_column (u : Finset ℕ) (c : ℕ → ℂ) (s : ℂ) (a : ℕ)
    (hs : 0 < s.re) (h : ∀ᶠ z in 𝓝 0, germ u c s z = 0) :
    ∀ᶠ z in 𝓝 0, germ u (fun i => ((a : ℂ)-i) * c i) (s+1) z = 0 := by
  filter_upwards [all_slit u,h.eventually_nhds] with z hz hv
  have ds := germ_deriv u c s z hz
  have d0 := ds.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq hv)
  have he : s * germ u (fun i => ((a : ℂ)-i) * c i) (s+1) z =
      (1 + (a : ℂ)*z) * (∑ i ∈ u, c i * (-s * (1 + (i : ℂ)*z)^(-s-1) * (i : ℂ))) +
      s * (a : ℂ) * germ u c s z := by
    unfold germ
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hp : (1 + (i : ℂ)*z)^(-s) =
        (1 + (i : ℂ)*z)^(-s-1) * (1 + (i : ℂ)*z) := by
      nth_rw 1 [← sub_add_cancel (-s) 1]
      rw [Complex.cpow_add _ _ (Complex.slitPlane_ne_zero (hz i hi)), Complex.cpow_one]
    rw [hp, show -(s + 1) = -s - 1 by ring]
    ring
  rw [d0,hv.self_of_nhds,mul_zero,mul_zero,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (fun h0 => by simp [h0] at hs)

theorem germ_independent (u : Finset ℕ) (c : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re)
    (h : ∀ᶠ z in 𝓝 0, germ u c s z = 0) : ∀ i ∈ u, c i = 0 := by
  induction u using Finset.induction_on generalizing c s with
  | empty => simp
  | @insert a u ha ih =>
    have h1 := remove_column (insert a u) c s a hs h
    have h2 : ∀ᶠ z in 𝓝 0, germ u (fun i => ((a : ℂ)-i) * c i) (s+1) z = 0 := by
      simpa [germ, sum_insert ha] using h1
    have h3 := ih _ (by simp only [Complex.add_re, Complex.one_re]; linarith) h2
    have hz : ∀ i ∈ u, c i = 0 := by
      intro i hi
      apply (mul_eq_zero.mp (h3 i hi)).resolve_left
      intro he
      have hai : a = i := by exact_mod_cast (sub_eq_zero.mp he)
      exact ha (hai.symm ▸ hi)
    have h0 := h.self_of_nhds
    rw [germ, sum_insert ha, sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])] at h0
    simp only [mul_zero,add_zero,Complex.one_cpow,mul_one] at h0
    simpa [h0] using hz

end

end Steps.Inverse
