import Steps.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-! A short binomial cover with slack over the elementary base 4. -/

namespace Steps

open Finset Nat

lemma prime_dvd_primorial {p m : ℕ} (hp : p.Prime) (hm : p ≤ m) : p ∣ primorial m :=
  dvd_prod_of_mem (s := (range (m + 1)).filter Nat.Prime) (fun i => i)
    (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)

lemma primorial_dvd {m n : ℕ} (h : m ≤ n) : primorial m ∣ primorial n := by
  apply prod_primes_dvd _ (fun _ t => (mem_filter.mp t).2.prime)
  intro p ht
  obtain ⟨ht, hp⟩ := mem_filter.mp ht
  exact prime_dvd_primorial hp (le_trans (Nat.le_of_lt_succ (mem_range.mp ht)) h)

private lemma carry {p a b : ℕ} (hp : p.Prime) (hc : p ≤ a % p + b % p) :
    p ∣ (a + b).choose a := by
  rw [← pow_one p, hp.pow_dvd_iff_le_factorization
    (Nat.choose_pos (Nat.le_add_right _ _)).ne']
  rw [add_comm a b, Nat.factorization_choose' hp
    (show Nat.log p (b + a) < Nat.log p (b + a) + 2 by omega)]
  apply Nat.succ_le_iff.mpr
  apply Finset.card_pos.mpr
  exact ⟨1, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, by simpa using hc⟩⟩

private lemma one_period (u p : ℕ) (h : p ≤ u) (hh : u < 2 * p) : u % p = u - p := by
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

private lemma two_bins {p n : ℕ} (hp : p.Prime) (h : n < p) (h' : p ≤ 6 * n) :
    p ∣ (6 * n).choose (3 * n) * (3 * n).choose n := by
  by_cases h3 : 3 * n < p
  · exact dvd_mul_of_dvd_left (hp.dvd_choose h3 (by omega) h') _
  by_cases h2 : 2 * n < p
  · exact dvd_mul_of_dvd_right (hp.dvd_choose h (by omega) (by omega)) _
  by_cases hd : 2 * p ≤ 3 * n
  · apply dvd_mul_of_dvd_right
    rw [show 3 * n = n + 2 * n by omega]
    apply carry hp
    rw [mod_eq_of_lt h, one_period (2 * n) p (by omega) (by omega)]
    omega
  · apply dvd_mul_of_dvd_left
    rw [show 6 * n = 3 * n + 3 * n by omega]
    apply carry hp
    rw [one_period (3 * n) p (by omega) (by omega)]
    omega

lemma six_primorial (n : ℕ) : primorial (6 * n) ≤ 2 ^ (11 * n) := by
  have hd : primorial (6 * n) ∣ primorial n *
      ((6 * n).choose (3 * n) * (3 * n).choose n) := by
    apply prod_primes_dvd _ (fun _ t => (mem_filter.mp t).2.prime)
    intro p ht
    obtain ⟨ht, hp⟩ := mem_filter.mp ht
    rcases le_or_gt p n with h | h
    · exact dvd_mul_of_dvd_left (prime_dvd_primorial hp h) _
    exact dvd_mul_of_dvd_right (two_bins hp h (Nat.le_of_lt_succ (mem_range.mp ht))) _
  have hpos := Nat.mul_pos (primorial_pos n)
    (Nat.mul_pos (Nat.choose_pos (show 3 * n ≤ 6 * n by omega))
      (Nat.choose_pos (show n ≤ 3 * n by omega)))
  refine (Nat.le_of_dvd hpos hd).trans ?_
  calc
    _ ≤ 4 ^ n * (2 ^ (6 * n) * 2 ^ (3 * n)) :=
      Nat.mul_le_mul (primorial_le_4_pow n)
        (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _))
    _ = _ := by
      rw [show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

theorem primorial_bound (m : ℕ) : primorial m ^ 6 ≤ 2 ^ (11 * m + 55) := by
  let n := (m + 5) / 6
  have h : m ≤ 6 * n := by dsimp [n]; omega
  have h' := (Nat.le_of_dvd (primorial_pos _) (primorial_dvd h)).trans (six_primorial n)
  refine (Nat.pow_le_pow_left h' 6).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)

end Steps
