import Steps.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Fintype.BigOperators

/-! An explicit bound for the sixth power of the divisor function. -/

namespace Steps

open Nat Finset

lemma divisor_product {b : ℕ} (hb : 0 < b) :
    b.divisors.card ≤ ∏ p ∈ b.primeFactors, (b.factorization p + 1) := by
  let T := b.primeFactors.pi (fun p => range (b.factorization p + 1))
  let f (d : ℕ) : ∀ p ∈ b.primeFactors, ℕ := fun p _ => d.factorization p
  have hdiv (d : ℕ) (hd : d ∈ b.divisors) :
      d ≠ 0 ∧ d.factorization ≤ b.factorization := by
    have h := (Nat.mem_divisors.mp hd).1
    have h' := (Nat.pos_of_dvd_of_pos h hb).ne'
    exact ⟨h', (Nat.factorization_le_iff_dvd h' hb.ne').mpr h⟩
  have hmap : Set.MapsTo f (↑b.divisors) (↑T) := by
    intro d hd
    exact mem_pi.mpr (fun p _ => mem_range.mpr (Nat.lt_succ_of_le ((hdiv d hd).2 p)))
  have hinj : Set.InjOn f (↑b.divisors) := by
    intro d hd e he h
    apply Nat.factorization_inj (hdiv d hd).1 (hdiv e he).1
    ext p
    by_cases h' : p ∈ b.primeFactors
    · exact congrFun (congrFun h p) h'
    · have hz : b.factorization p = 0 := by
        by_contra hz
        exact h' (show p ∈ b.factorization.support from Finsupp.mem_support_iff.mpr hz)
      have := (hdiv d hd).2 p
      have := (hdiv e he).2 p
      omega
  simpa only [T, card_pi, card_range] using card_le_card_of_injOn f hmap hinj

lemma first_power (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

/-- Upper bounds for (e+1)^6 / p^e, rounded up. -/
private def price (p : ℕ) : ℕ :=
  if p = 2 then 2076 else if p = 3 then 193 else if p = 5 then 33 else
  if p = 7 then 15 else if p = 11 then 7 else if p = 13 then 5 else
  if p = 17 ∨ p = 19 then 4 else if p = 23 ∨ p = 29 ∨ p = 31 then 3 else
  if p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 then 2 else 1

set_option maxHeartbeats 2000000 in
private theorem table : ∀ p < 64, p.Prime → ∀ e < 9, (e + 1) ^ 6 ≤ price p * p ^ e := by
  decide +kernel

private lemma propagate (e : ℕ) (he : 8 ≤ e) : (e + 2) ^ 6 ≤ 2 * (e + 1) ^ 6 := by
  have h := Nat.pow_le_pow_left (show 9 * (e + 2) ≤ 10 * (e + 1) by omega) 6
  rw [mul_pow, mul_pow] at h
  exact Nat.le_of_mul_le_mul_left (h.trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))) (by decide : 0 < 9 ^ 6)

private theorem estimate {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (e + 1) ^ 6 ≤ (if p < 64 then price p else 1) * p ^ e := by
  split
  next hl =>
    rcases lt_or_ge e 8 with he | he
    · exact table p hl hp e (by omega)
    induction e, he using Nat.le_induction with
    | base => exact table p hl hp _ (by decide)
    | succ e he ih =>
      refine (propagate e he).trans ?_
      exact (Nat.mul_le_mul hp.two_le ih).trans (by rw [pow_succ]; exact le_of_eq (by ring))
  next hl =>
    rw [one_mul]
    refine (Nat.pow_le_pow_left (first_power e) _).trans ?_
    rw [← pow_mul, mul_comm e, pow_mul]
    exact Nat.pow_le_pow_left (not_lt.mp hl) _

set_option maxHeartbeats 2000000 in
private theorem total_price : (∏ p ∈ range 64, price p) ≤ 2 ^ 49 := by
  decide +kernel

theorem divisor_six {b : ℕ} (hb : 0 < b) :
    b.divisors.card ^ 6 ≤ 2 ^ 49 * b := by
  let P := b.primeFactors
  have hs : P.filter (fun p => p < 64) ⊆ range 64 :=
    fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have he : (∏ p ∈ P, p ^ b.factorization p) = b := Nat.factorization_prod_pow_eq_self hb.ne'
  refine (Nat.pow_le_pow_left (divisor_product hb) 6).trans ?_
  rw [← Finset.prod_pow]
  refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun p hp => estimate (Nat.prime_of_mem_primeFactors hp) (b.factorization p))).trans ?_
  rw [prod_mul_distrib, ← Finset.prod_filter, he]
  apply Nat.mul_le_mul_right
  refine le_trans (Finset.prod_le_prod_of_subset_of_one_le' hs ?_) total_price
  intro p _ _
  unfold price
  split_ifs <;> decide

end Steps
