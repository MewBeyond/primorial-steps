import Mathlib.NumberTheory.Bertrand

/-! An exponential lower bound by the central binomial coefficient. -/

namespace Steps.Sieve

open Finset
open scoped Classical BigOperators

noncomputable section

open Nat

lemma choose_primorial {n : ℕ} (hn : 0 < n) :
    centralBinom n ≤ (2*n)^sqrt (2*n)*primorial (2*n) := by
  let P := (range (2*n+1)).filter Nat.Prime
  let w (p : ℕ) := if p ≤ sqrt (2*n) then 2*n else 1
  have hpos : 0 < 2*n := by omega
  have hw : ∏ p ∈ P, w p ≤ (2*n)^sqrt (2*n) := by
    have hs : P.filter (· ≤ sqrt (2*n)) ⊆ Icc 1 (sqrt (2*n)) := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.pos,he⟩
    unfold w
    rw [← prod_filter,prod_const]
    refine Nat.pow_le_pow_right hpos ((card_le_card hs).trans ?_)
    rw [Nat.card_Icc,Nat.add_sub_cancel]
  have hp : (∏ p ∈ P, p^(centralBinom n).factorization p) = centralBinom n := by
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    refine prod_filter_of_ne fun p _ h => ?_
    by_contra! h'
    rw [factorization_eq_zero_of_non_prime _ h',pow_zero] at h
    exact h rfl
  have ht (p) (hx : p ∈ P) : p^(centralBinom n).factorization p ≤ w p*p := by
    have h := (mem_filter.mp hx).2
    unfold w
    split
    · exact (Nat.pow_factorization_choose_le hpos).trans (Nat.le_mul_of_pos_right _ h.pos)
    next he =>
      rw [one_mul]
      exact (Nat.pow_le_pow_right h.pos
        (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp he)))).trans_eq (pow_one _)
  have hd := prod_le_prod (fun p _ => Nat.zero_le _) ht
  rw [prod_mul_distrib,hp] at hd
  exact hd.trans (Nat.mul_le_mul_right _ hw)

lemma primorial_lower {n : ℕ} (h : 512 ≤ n) : 4^(2*n/3) < primorial (2*n) := by
  have he := (bertrand_main_inequality h).trans_lt
    (Nat.four_pow_lt_mul_centralBinom n (by omega))
  have ht := he.trans_le (Nat.mul_le_mul_left _ (choose_primorial (n:=n) (by omega)))
  rw [← mul_assoc] at ht
  exact Nat.lt_of_mul_lt_mul_left ht


end

end Steps.Sieve
