import Steps.TailPositive
import Mathlib.NumberTheory.LSeries.Linearity

/-! Removing the positive part of an absolute-moment hypothesis. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def coeff (E : ℕ → ℝ) (n : ℕ) : ℂ := ↑(E n / (n:ℝ))

lemma coeff_iff (E : ℕ → ℝ) (s : ℂ) :
    LSeriesSummable (coeff E) s ↔ Summable fun n => ‖E n‖ * wt s.re n := by
  rw [LSeriesSummable,← summable_norm_iff]
  refine summable_congr_atTop ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [LSeries.norm_term_eq,if_neg hn.ne',coeff,Complex.norm_real,norm_div,
    Real.norm_of_nonneg hp.le,wt,show -s.re-1 = -(s.re+1) by ring,
    Real.rpow_neg hp.le,Real.rpow_add_one hp.ne']
  simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]

variable {τ : Line}

lemma coeff_moment {E : ℕ → ℝ} (he : Beyond τ E) {s : ℂ} (hs : τ.val < s.re) :
    LSeriesSummable (coeff E) s := (coeff_iff _ _).mpr (he _ hs)

lemma coeff_holo {E : ℕ → ℝ} (he : Beyond τ E) :
    DifferentiableOn ℂ (LSeries (coeff E)) (subdisc τ) := by
  have hu : LSeries.abscissaOfAbsConv (coeff E) ≤ (τ.val:EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      fun x hx => coeff_moment he (s:=↑x) hx
  exact (LSeries_differentiableOn _).mono fun s hs =>
    hu.trans_lt (EReal.coe_lt_coe_iff.mpr (inside_subdisc hs))

open scoped ComplexOrder

lemma signed_series {a b : ℕ → ℂ} (ha : 0 ≤ a + b)
    (hb : ∀ s : ℂ, τ.val < s.re → LSeriesSummable b s)
    (hc : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F disc)
    (hg : DifferentiableOn ℂ (LSeries b) (subdisc τ))
    (he : F =ᶠ[𝓝 centerPoint] LSeries a) {σ : ℝ} (hσ : τ.val < σ) :
    LSeriesSummable a σ := by
  have hab : ∀ s : ℂ, 1 < s.re → LSeriesSummable (a+b) s :=
    fun s hs => LSeriesSummable.add (hc s hs) (hb s (lt_trans τ.property.2 hs))
  have hid : (F + LSeries b) =ᶠ[𝓝 centerPoint] LSeries (a+b) := by
    filter_upwards [he,Complex.continuous_re.continuousAt.eventually (lt_mem_nhds center_re)]
      with s hs h
    have hu : 1 < s.re := h
    rw [Pi.add_apply,hs,LSeries_add (hc s hu) (hb s (by linarith [τ.property.2]))]
  have h := LSeriesSummable.sub (disc_landau ha hab ((hf.mono (subdisc_subset τ)).add hg) hid hσ) (hb σ hσ)
  rwa [add_sub_cancel_right] at h

lemma coeff_nn (E : ℕ → ℝ) : 0 ≤ coeff E + coeff (fun n => max 0 (-E n)) := by
  intro n
  simp only [Pi.zero_apply,Pi.add_apply,coeff,← Complex.ofReal_add,← add_div,
    Complex.zero_le_real]
  exact div_nonneg (by linarith [le_max_right (0:ℝ) (-E n)]) (by positivity)

theorem one_sided {E : ℕ → ℝ} (hneg : Beyond τ fun n => max 0 (-E n))
    (hc : ∀ s : ℂ, 1 < s.re → LSeriesSummable (coeff E) s)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F disc)
    (he : F =ᶠ[𝓝 centerPoint] LSeries (coeff E)) : Beyond τ E := by
  intro σ hσ
  have h := signed_series (coeff_nn E) (fun _ hs => coeff_moment hneg hs)
    hc hf (coeff_holo hneg) he hσ
  rw [coeff_iff,Complex.ofReal_re] at h
  exact h

end

end Steps.Inverse
