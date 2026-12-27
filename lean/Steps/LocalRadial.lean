import Steps.Germ

/-! Subtract a multiple of a complex power. Its radial increment absorbs
    the remaining terms when the real part of the exponent is nonzero. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

lemma little_ratio {f g : ℂ → ℂ} {L : ℂ}
    (hf : HasDerivAt f 0 0) (hg : HasDerivAt g L 0)
    (hz : f 0 = 0) (hw : g 0 = 0) (hL : L ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖f z‖ ≤ ε * ‖g z‖ := by
  have hs : Tendsto (fun z : ℂ => ‖z‖⁻¹ * ‖f z‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_add,hz,sub_zero,smul_eq_mul,norm_mul,norm_inv,norm_zero] using
      hf.tendsto_slope_zero.norm
  have ht : Tendsto (fun z : ℂ => ε * (‖z‖⁻¹ * ‖g z‖)) (𝓝[≠] 0) (𝓝 (ε * ‖L‖)) := by
    simpa only [zero_add,hw,sub_zero,smul_eq_mul,norm_mul,norm_inv] using
      hg.tendsto_slope_zero.norm.const_mul ε
  filter_upwards [hs.eventually_lt ht (mul_pos hε (norm_pos_iff.mpr hL)),
      self_mem_nhdsWithin] with z hh hn
  have hp : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hn)
  rw [mul_left_comm ε] at hh
  exact le_of_lt ((mul_lt_mul_iff_right₀ hp).mp hh)

def inc (q : ℕ) (w z : ℂ) := (1+q*z)^w - 1

lemma inc_deriv (q : ℕ) (w : ℂ) :
    HasDerivAt (inc q w) (w * q) 0 := by
  have d : HasDerivAt (fun z : ℂ => 1+(q : ℂ)*z) (q : ℂ) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).const_mul (q : ℂ)).const_add 1)
  unfold inc
  simpa using ((d.cpow_const (c:=w) (by simp)).sub_const 1)

lemma radial_error {q : ℕ} (hq : 0 < q) (w : ℂ) (hw : w.re ≠ 0)
    (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ‖z * g z - c * inc q w z‖ ≤ ‖c‖/2 * ‖inc q w.re z‖ := by
  have hn : w ≠ 0 := fun h => by simp [h] at hw
  have ht : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  let c := g 0 / (w * q)
  have hc : c ≠ 0 := div_ne_zero h0 (mul_ne_zero hn ht)
  refine ⟨c,hc,?_⟩
  have hd : HasDerivAt (fun z => z * g z - c * inc q w z) 0 0 := by
    have hdg := (hasDerivAt_id' (0 : ℂ)).mul hg.differentiableAt.hasDerivAt
    have hdc := (inc_deriv q w).const_mul c
    simpa [Pi.mul_def,c,div_mul_cancel₀ _ (mul_ne_zero hn ht)] using hdg.sub hdc
  exact little_ratio hd (inc_deriv q w.re) (by simp [inc]) (by simp [inc])
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hw) ht) (by positivity)

end

end Steps.Inverse
