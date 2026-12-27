import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith

/-! A local inequality for an analytic function prevents a nontrivial zero
    of any multiplicity. A tilted half-plane avoids the pole at one. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Metric

lemma local_zero (f : ℂ → ℂ) (z : ℂ) (hz : f z = 0) {M : ℝ} (hM : 0 < M)
    (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w ∧ ‖deriv f w‖ ≤ M * ‖f w‖) :
    f =ᶠ[𝓝 z] 0 := by
  have h' := h.and (gt_mem_nhds (show dist z z < 1/M by rw [dist_self]; positivity)
    |> (continuousAt_id.dist continuousAt_const).eventually)
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.eventually_iff.mp h'
  have hc : z ∈ closedBall z r := mem_closedBall_self hr.le
  have hd : ∀ w ∈ closedBall z r, DifferentiableAt ℂ f w := fun w hw => (hs hw).1.1
  have hf : ContinuousOn f (closedBall z r) := fun w hw => (hd w hw).continuousAt.continuousWithinAt
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn ⟨z,hc⟩ hf.norm
  have hb : ∀ w ∈ closedBall z r, ‖deriv f w‖ ≤ M * ‖f y‖ :=
    fun w hw => (hs hw).1.2.trans (mul_le_mul_of_nonneg_left (hmax hw) hM.le)
  have hle := Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_closedBall z r) hc hy
  rw [hz, sub_zero, mul_comm M, mul_assoc] at hle
  have hsmall : M * ‖y - z‖ < 1 := by
    have hh : dist y z < 1/M := (hs hy).2
    rwa [dist_eq_norm,lt_div_iff₀' hM] at hh
  have hzero : ‖f y‖ = 0 := by
    by_contra hne
    have hh := mul_lt_mul_of_pos_left hsmall (lt_of_le_of_ne' (norm_nonneg _) hne)
    rw [mul_one] at hh
    exact (not_lt_of_ge hle) hh
  filter_upwards [closedBall_mem_nhds z hr] with w hw
  apply norm_eq_zero.mp
  exact le_antisymm ((show ‖f w‖ ≤ ‖f y‖ from hmax hw).trans_eq hzero) (norm_nonneg _)

lemma no_cancellation {U : Set ℂ} (ho : IsOpen U) (hp : IsPreconnected U)
    {z a : ℂ} (hz : z ∈ U) (ha : a ∈ U)
    {f g p : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hh : AnalyticOnNhd ℂ p U) (hna : f a ≠ 0) (hnz : p z ≠ 0)
    (he : ∀ᶠ w in 𝓝 a, p w * deriv f w = g w * f w) : f z ≠ 0 := by
  intro h0
  have had : Set.EqOn (fun w => p w * deriv f w) (fun w => g w * f w) U :=
    (hh.mul hf.deriv).eqOn_of_preconnected_of_eventuallyEq (hg.mul hf) hp ha he
  let M := ‖g z / p z‖ + 1
  have hM : 0 < M := by unfold M; positivity
  have hl : ∀ᶠ w in 𝓝 z, ‖g w / p w‖ < M :=
    (((hg z hz).continuousAt.div (hh z hz).continuousAt hnz).norm).eventually
      (gt_mem_nhds (show ‖g z / p z‖ < M by unfold M; linarith))
  have hx : f =ᶠ[𝓝 z] 0 := by
    apply local_zero f z h0 hM
    filter_upwards [ho.eventually_mem hz,hl,(hh z hz).continuousAt.eventually_ne hnz]
      with w hw hb hn
    refine ⟨(hf w hw).differentiableAt,?_⟩
    have hw' : p w * deriv f w = g w * f w := had hw
    have hq : deriv f w = g w / p w * f w := by
      rw [div_mul_eq_mul_div,eq_div_iff hn,mul_comm]
      exact hw'
    rw [hq,norm_mul]
    exact mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)
  exact hna (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hp hz hx ha)

lemma tilted {z : ℂ} {β : ℝ} (hl : β < z.re) (hu : z.re < 1) :
    ∃ (U : Set ℂ) (a : ℂ), IsOpen U ∧ IsPreconnected U ∧ z ∈ U ∧ a ∈ U ∧
       2 < a.re ∧ ∀ w ∈ U, β < w.re ∧ w ≠ 1 := by
  obtain ⟨t, ht,htz⟩ : ∃ t : ℝ, t*t = 1 ∧ 0 ≤ t*z.im := by
    by_cases h : 0 ≤ z.im
    · exact ⟨1,by norm_num,by simpa⟩
    · exact ⟨-1,by norm_num,by simp; linarith⟩
  let L := Complex.reCLM - t • Complex.imCLM
  let U := {w : ℂ | β < w.re} ∩ {w | L w < 1}
  refine ⟨U,3+(3*t : ℝ)*Complex.I,?_,?_,⟨hl,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt L.continuous continuous_const)
  · exact ((convex_halfSpace_gt Complex.reCLM.isLinear β).inter
      (convex_halfSpace_lt L.isLinear 1)).isPreconnected
  · change L z < 1
    simp [L]
    linarith
  · simp
    linarith
  · change L _ < 1
    simp [L]
    nlinarith
  · norm_num
  · intro w hw
    refine ⟨hw.1, ?_⟩
    rintro rfl
    have ht' : L 1 < 1 := hw.2
    simp [L] at ht'

end

end Steps.Inverse
