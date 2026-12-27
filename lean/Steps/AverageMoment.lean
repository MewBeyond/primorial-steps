import Steps.AverageWindow

/-! Local analytic continuation of the envelope. At the pole the two
    residues agree, so their difference is an ordinary divided difference. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope DirichletCharacter
open scoped ArithmeticFunction.vonMangoldt LSeries.notation

def continued (b : ℕ) (s : ℂ) :=
  dslope (fun z => multiplier b z - (scaleSum b : ℂ) * regZeta z) 1 s -
    multiplier b s * deriv regZeta s / regZeta s

lemma continued_diff (b : ℕ) : DifferentiableOn ℂ (continued b) disc := by
  have hd : DifferentiableOn ℂ (multiplier b) disc :=
    (truncation_analytic _ b disc disc_open).differentiableOn
  have he : DifferentiableOn ℂ regZeta disc := reg_entire.differentiableOn
  have ho : (1:ℂ) ∈ disc := by
    simpa only [Complex.ofReal_one] using
      subdisc_subset mid (real_subdisc (τ:=mid) (σ:=1) (by change (1:ℝ)/2 < 1; norm_num) le_rfl)
  have hg := (Complex.differentiableOn_dslope (disc_open.mem_nhds ho)).mpr
    (hd.sub (he.const_mul (scaleSum b : ℂ)))
  exact hg.sub ((hd.mul (he.analyticOnNhd disc_open).deriv.differentiableOn).div he (fun _ hs => disc_nonzero hs))

lemma continued_eq (b : ℕ) {s : ℂ} (hs : 1 < s.re) :
    continued b s = transform (complexSeq (envelope b)) s := by
  have h : s ≠ 1 := fun e => by simp [e] at hs
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  have hm := sub_ne_zero.mpr h
  rw [eq_sub_iff_add_eq.mpr (envelope_transform b hs)]
  rw [continued,dslope_of_ne _ h,slope_def_field,multiplier_one,reg_one,
    reg_deriv h,reg_eq h]
  field_simp
  ring

theorem envelope_moment {τ : Line} (b : ℕ) (h : Beyond τ fun n => max 0 (-envelope b n)) :
    Beyond τ (envelope b) := by
  apply abel_one_sided (envelope_linear b) h (continued_diff b)
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds center_re)]
    with z hz
  exact continued_eq b hz

end

end Steps.Inverse
