import Steps.CutSieve

/-! Separation of the two terms, allowing a zero constant term. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

lemma separated_terms {A c a b z : ℂ} (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : z ≠ 0)
    (hs : A = 0 ∨
      (‖a‖ ≤ ‖b‖ ∧ ‖A‖ < ‖c‖/2 * ‖z‖) ∨
      (‖b‖ ≤ ‖a‖ ∧ 2 * ‖c‖ * ‖z‖ < ‖A‖)) :
    ‖c‖/2 * ‖b‖ * ‖z‖ < ‖A*a + c*b*z‖ := by
  have hp : 0 < ‖c‖ * ‖b‖ * ‖z‖ := by
    have := norm_pos_iff.mpr hc
    have := norm_pos_iff.mpr hb
    have := norm_pos_iff.mpr hz
    positivity
  have h := abs_norm_sub_norm_le (A*a) (-(c*b*z))
  rw [norm_neg,norm_mul,norm_mul,norm_mul,sub_neg_eq_add] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rcases hs with he|⟨hl,hh⟩|⟨hl,hh⟩
  · rw [he,zero_mul,zero_add,norm_mul,norm_mul]
    linarith
  · have hlt := (mul_le_mul_of_nonneg_left hl (norm_nonneg A)).trans_lt
      (mul_lt_mul_of_pos_right hh (norm_pos_iff.mpr hb))
    linarith
  · have hlt := (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * ‖c‖ * ‖z‖)).trans_lt
      (mul_lt_mul_of_pos_right hh (norm_pos_iff.mpr ha))
    linarith

open DirichletCharacter

variable {q N : ℕ} {s w : ℂ} (χ : DirichletCharacter ℂ q)

lemma dominant_factor (hl : 0 < s.re) (hr : s.re < 1) (hw : GoodOrder s w)
    (hN : LargeEnough s N) (A : ℂ) {c : ℂ} (hc : c ≠ 0) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, NewFactors q N S →
      ‖c‖/2 * ‖∏ p ∈ S, cutTerm χ s w p‖ * ‖(X:ℂ)^w‖ <
      ‖A * (∏ p ∈ S, levelTerm χ s p) + c * (∏ p ∈ S, cutTerm χ s w p) * (X:ℂ)^w‖ := by
  have ha : ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, NewFactors q N S →
      A = 0 ∨
      (‖∏ p ∈ S, levelTerm χ s p‖ ≤ ‖∏ p ∈ S, cutTerm χ s w p‖ ∧
        ‖A‖ < ‖c‖/2 * ‖(X:ℂ)^w‖) ∨
      (‖∏ p ∈ S, cutTerm χ s w p‖ ≤ ‖∏ p ∈ S, levelTerm χ s p‖ ∧
        2 * ‖c‖ * ‖(X:ℂ)^w‖ < ‖A‖) := by
    by_cases h : A = 0
    · exact Eventually.of_forall fun _ _ _ => Or.inl h
    rcases hw with h0|h1
    · subst w
      have hp : 0 < ‖c‖/2 := half_pos (norm_pos_iff.mpr hc)
      have ht := (tendsto_rpow_atTop (sub_pos.mpr hr)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
      filter_upwards [ht.eventually (eventually_gt_atTop (‖A‖/(‖c‖/2))),
        eventually_gt_atTop (0:ℕ)] with X hx hX S hS
      refine Or.inr (Or.inl ⟨compare_growing χ hN hS,?_⟩)
      rw [norm_nat_complex hX,Complex.sub_re,Complex.one_re,mul_comm]
      exact (div_lt_iff₀ hp).mp hx
    · have ht : w.re < 0 := by linarith
      have hh := ((tendsto_rpow_neg_atTop (neg_pos.mpr ht)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2 * ‖c‖)
      rw [neg_neg,mul_zero] at hh
      filter_upwards [hh.eventually (gt_mem_nhds (norm_pos_iff.mpr h)),
        eventually_gt_atTop (0:ℕ)] with X hx hX S hS
      refine Or.inr (Or.inr ⟨compare_shrinking χ hN hS h1,?_⟩)
      rw [norm_nat_complex hX]
      exact hx
  filter_upwards [ha,eventually_gt_atTop (0:ℕ)] with X hi hX S hS
  have hz : (X:ℂ)^w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hX.ne'))
  exact separated_terms hc (level_ne χ hN hS)
    (prod_ne_zero_iff.mpr fun p hp => cut_nonzero χ hw (hS p hp).1 (hS p hp).2.1)
    hz (hi S hS)

end

end Steps.Inverse
