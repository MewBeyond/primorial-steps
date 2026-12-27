import Steps.IndependentPeriods
import Mathlib.Analysis.Complex.RemovableSingularity

/-! A second-order comparison for the increment at one complete period. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

lemma slope_bound {f g : ℂ → ℂ} {a b : ℂ} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) (h0 : f 0 = 0) (h1 : g 0 = 0) (hb : b ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖f z‖ ≤ K * ‖g z‖ := by
  let K := (‖a‖+1)/‖b‖
  have hp := norm_pos_iff.mpr hb
  have hK : 0 < K := by unfold K; positivity
  have hv : ‖a‖ < K * ‖b‖ := by
    unfold K
    rw [div_mul_cancel₀ _ hp.ne']
    linarith
  have hs : Tendsto (fun z : ℂ => ‖z‖⁻¹ * ‖f z‖) (𝓝[≠] 0) (𝓝 ‖a‖) := by
    simpa only [zero_add,h0,sub_zero,smul_eq_mul,norm_mul,norm_inv] using
      hf.tendsto_slope_zero.norm
  have ht : Tendsto (fun z : ℂ => K * (‖z‖⁻¹ * ‖g z‖)) (𝓝[≠] 0) (𝓝 (K * ‖b‖)) := by
    simpa only [zero_add,h1,sub_zero,smul_eq_mul,norm_mul,norm_inv] using
      hg.tendsto_slope_zero.norm.const_mul K
  refine ⟨K,hK,?_⟩
  filter_upwards [hs.eventually_lt ht hv,self_mem_nhdsWithin] with z hh hn
  have hz : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hn)
  rw [mul_left_comm K] at hh
  exact ((mul_lt_mul_iff_right₀ hz).mp hh).le

lemma slope_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    DifferentiableAt ℂ (dslope f 0) 0 := by
  have ht := Complex.analyticAt_iff_eventually_differentiableAt.mp hf
  obtain ⟨U,hu,ho,h0⟩ := mem_nhds_iff.mp ht
  have hU : U ∈ 𝓝 (0:ℂ) := ho.mem_nhds h0
  have h : DifferentiableOn ℂ f U := fun z hz =>
    (show DifferentiableAt ℂ f z from hu hz).differentiableWithinAt
  exact ((Complex.differentiableOn_dslope hU).mpr h).differentiableAt hU

lemma inc_analytic (q : ℕ) (w : ℂ) : AnalyticAt ℂ (inc q w) 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have h : ContinuousAt (fun z : ℂ => 1+(q:ℂ)*z) 0 := by fun_prop
  filter_upwards [h.eventually (Complex.isOpen_slitPlane.eventually_mem (by simp))] with z hz
  have hd : DifferentiableAt ℂ (fun z : ℂ => 1+(q:ℂ)*z) z := by fun_prop
  exact (hd.cpow_const hz).sub_const _

lemma increment_model {q : ℕ} (hq : 0 < q) (w : ℂ) (hw : w ≠ 0) (hu : w.re < 1)
    (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      ‖z*g z-c*inc q w z‖ ≤ ‖z‖ * (K * ‖inc q (↑(w-1).re) z‖) := by
  have ht : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  let c := g 0 / (w*q)
  have hc : c ≠ 0 := div_ne_zero h0 (mul_ne_zero hw ht)
  let F := fun z : ℂ => z*g z - c*inc q w z
  have hF : AnalyticAt ℂ F 0 :=
    (analyticAt_id.mul hg).sub (analyticAt_const.mul (inc_analytic q w))
  have hd : HasDerivAt F 0 0 := by
    have ha := (hasDerivAt_id' (0:ℂ)).mul hg.differentiableAt.hasDerivAt
    simpa [Pi.mul_def,F,c,div_mul_cancel₀ _ (mul_ne_zero hw ht)] using
      ha.sub ((inc_deriv q w).const_mul c)
  have hz : F 0 = 0 := by simp [F,inc]
  have hd0 : dslope F 0 0 = 0 := (dslope_same _ _).trans hd.deriv
  have hv : (w-1).re ≠ 0 := by simp; linarith
  obtain ⟨K,hK,hL⟩ := slope_bound (slope_analytic hF).hasDerivAt
    (inc_deriv q (↑(w-1).re)) hd0 (by simp [inc])
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hv) ht)
  refine ⟨c,hc,K,hK,?_⟩
  filter_upwards [hL,self_mem_nhdsWithin] with z h he
  change ‖F z‖ ≤ _
  have hne : z ≠ 0 := he
  rw [dslope_of_ne _ hne,slope_def_field,hz,sub_zero,sub_zero,norm_div] at h
  rw [mul_comm]
  exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mp h

end

end Steps.Inverse
