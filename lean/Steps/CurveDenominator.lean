import Steps.CurveLeading
import Steps.BoxCharge
import Steps.BoxPrices

/-! Effective denominator without any coprimality assumption on the input coefficients. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
lemma least_multiple {E c : ℕ} (he : 0 < E) (hc : 0 < c) :
    ∃ K : ℕ, 0 < K ∧ E ≤ K*c ∧ ∀ z : ℕ, E ∣ z*c → K ∣ z := by
  have ht : ∃ k, 0 < k ∧ E ∣ k*c := ⟨E,he,dvd_mul_right _ _⟩
  let K := Nat.find ht
  obtain ⟨hk,hd⟩ := Nat.find_spec ht
  change 0 < K at hk
  change E ∣ K*c at hd
  refine ⟨K,hk,Nat.le_of_dvd (Nat.mul_pos hk hc) hd,fun z hz => Nat.dvd_of_mod_eq_zero ?_⟩
  by_contra hn
  have hm : E ∣ z%K*c := by
    rw [Nat.mod_eq_sub_mul_div,Nat.sub_mul,mul_right_comm]
    exact Nat.dvd_sub hz (dvd_mul_of_dvd_left hd _)
  exact (Nat.mod_lt z hk).not_ge (Nat.find_min' ht ⟨Nat.pos_of_ne_zero hn,hm⟩)

theorem leading_index {D c : ℤ} (hd : D ≠ 0) (hc : c ≠ 0) :
    ∃ K : ℕ, 0 < K ∧ D.natAbs ≤ K*c.natAbs ∧ ∀ z : ℤ, D ∣ z*c → (K:ℤ) ∣ z := by
  obtain ⟨K,hk,hl,hh⟩ := least_multiple (Int.natAbs_pos.mpr hd) (Int.natAbs_pos.mpr hc)
  refine ⟨K,hk,hl,fun z hz => Int.natAbs_dvd_natAbs.mp ?_⟩
  rw [Int.natAbs_natCast]
  exact hh _ (by rw [← Int.natAbs_mul];exact Int.natAbs_dvd_natAbs.mpr hz)

set_option exponentiation.threshold 1024

lemma price_labels {m N K : ℕ} (hr : Rate m N) (hk : 0 < K) (hl : K ≤ (m^4)^4) :
    4^K.primeFactors.card ≤ N := by
  have hM := hk.trans_le hl
  have hu : K^4 ≤ (m^4)^1000 := by
    refine (Nat.pow_le_pow_left hl _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by
      intro hz
      rw [hz] at hM
      simp at hM)) (by decide)
  have he : 5^K.primeFactors.card ≤ N := by
    refine le_trans ?_ ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hr _ (Nat.pow_pos hk) hu))
    rw [Nat.card_divisors (by positivity : K^4 ≠ 0),Nat.primeFactors_pow K (by decide : 4 ≠ 0),
      ← prod_const]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => ?_)
    obtain ⟨hp,hp',hb'⟩ := Nat.mem_primeFactors.mp hp
    have := hp.factorization_pos_of_dvd hb' hp'
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    omega
  exact (Nat.pow_le_pow_left (by decide : 4 ≤ 5) _).trans he

end

end Steps.Curve
