import Steps.Four
import Steps.Shapes

/-! Bounds for the height of a potential counterexample. -/

namespace Steps.Four

open Nat Finset

set_option exponentiation.threshold 8192
set_option maxRecDepth 4096

def lastStart (m a b : ℕ) : ℕ := a + (m - 4) * b

lemma last_top {m : ℕ} (hm : 4 ≤ m) (a b : ℕ) :
    lastStart m a b + 3 * b = top m a b := by
  unfold top lastStart
  rw [add_assoc, ← add_mul, show m - 4 + 3 = m - 1 by omega]

/-- All occurrences in this product use the same set of deficient primes. -/
theorem last_rad {m a b k r : ℕ} (hm : 4 ≤ m) (ha : 0 < a) (hr : 1 ≤ r) (hk : r ≤ k) :
    rad (F (lastStart m a b) b) ^ r ≤ top m a b ^ 4 * weight k m a b ^ (r - 1) := by
  let x := lastStart m a b
  let S := weight k m a b
  let H := top m a b
  have hx : 0 < x := by unfold x lastStart; omega
  have hf : 0 < F x b := prod_pos (fun i _ => by omega)
  have hs : 0 < S := weight_pos _ _ _ _
  have hd : rad (F x b) ^ r ∣ F x b * S ^ (r - 1) := by
    apply power_product (fun _ h => Nat.prime_of_mem_primeFactors h)
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    by_cases hd' : p ^ r ∣ F x b
    · exact dvd_mul_of_dvd_left hd' _
    obtain ⟨i, hi, hv⟩ := (h.prime.dvd_finset_prod_iff (fun j => x + j * b)).mp hd
    have hni : ¬ p ^ k ∣ x + i * b :=
      fun ht => hd' (dvd_trans (Nat.pow_dvd_of_le_of_pow_dvd hk ht) (dvd_prod_of_mem _ hi))
    have hi' : m - 4 + i < m := by have := mem_range.mp hi; omega
    have hu : p ∣ S := by
      apply forced ha hi' h
      · simpa only [x, lastStart, add_mul, add_assoc] using hv
      · simpa only [x, lastStart, add_mul, add_assoc] using hni
    rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ', show (r - 1).succ = r by omega]]
    exact Nat.mul_dvd_mul hd (pow_dvd_pow_of_dvd hu _)
  have hh : F x b ≤ H ^ 4 := by
    have he : H ^ 4 = ∏ _ ∈ range 4, H := by rw [prod_const, card_range]
    rw [he]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    have := mem_range.mp hi
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right b (by omega : i ≤ 3)) x).trans_eq
      (last_top hm a b)
  exact (Nat.le_of_dvd (Nat.mul_pos hf (Nat.pow_pos hs)) hd).trans (Nat.mul_le_mul_right _ hh)

theorem last_height {m a b K : ℕ} (hf : IntegerABC K) (hm : 4 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    top m a b ^ 2044 ≤ 81 ^ 511 * K *
      (rad (F (lastStart m a b) b) * (b * (2 * lastStart m a b + 3 * b))) ^ 512 := by
  have hxy : (lastStart m a b).Coprime b :=
    (Nat.coprime_add_mul_right_left _ _ _).mpr hab
  have h := height hf (by unfold lastStart; omega) hb hxy
  rwa [last_top hm] at h

/-- For squares one uses the reduced step explicitly. -/
theorem quadratic_bound {m a b K : ℕ} (hf : IntegerABC K) (hm : 4 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    top m a b ^ 508 ≤ 81 ^ 511 * K * 2 ^ 512 * (weight 2 m a b * b ^ 2) ^ 256 := by
  let H := top m a b
  let x := lastStart m a b
  let R := rad (F x b)
  let S := weight 2 m a b
  have hp : 0 < H := by unfold H top; omega
  have hl : 2 * x + 3 * b ≤ 2 * H := by
    have : x + 3 * b = H := last_top hm a b
    omega
  have hr : R ^ 2 ≤ H ^ 4 * S := by
    simpa only [show 2 - 1 = (1 : ℕ) by decide, pow_one] using last_rad (b := b) (k := 2) hm ha (by decide : 1 ≤ 2) le_rfl
  have hv : (R * (b * (2 * x + 3 * b))) ^ 512 ≤
      2 ^ 512 * (S * b ^ 2) ^ 256 * H ^ 1536 := by
    rw [show 512 = 2 * 256 by decide, pow_mul, mul_pow R _ 2, mul_pow b _ 2]
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul hr
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2))) _).trans ?_
    rw [show 1536 = 6 * 256 by decide, pow_mul 2 2, pow_mul H 6,
      ← mul_pow (2 ^ 2) (S * b ^ 2) 256, ← mul_pow (2 ^ 2 * (S * b ^ 2)) (H ^ 6) 256]
    exact Nat.pow_le_pow_left (le_of_eq (by ring)) 256
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hp : 0 < H ^ 1536)
  change H ^ 508 * H ^ 1536 ≤ _
  rw [← pow_add]
  exact (last_height hf hm ha hb hab).trans ((Nat.mul_le_mul_left _ hv).trans_eq
    (by simp only [mul_assoc, S]))

/-- At every order at least three the reduced step disappears. -/
theorem higher_bound {m a b k K : ℕ} (hf : IntegerABC K) (hm : 4 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hk : 3 ≤ k) :
    top m a b ^ 1012 ≤ (81 ^ 511 * K) ^ 3 * weight k m a b ^ 1024 := by
  let H := top m a b
  let x := lastStart m a b
  let R := rad (F x b)
  let S := weight k m a b
  have hp : 0 < H := by unfold H top; omega
  have hl : b * (2 * x + 3 * b) ≤ H ^ 2 := by
    have : x + 3 * b = H := last_top hm a b
    rw [← this]
    nlinarith
  have hr : R ^ 3 ≤ H ^ 4 * S ^ 2 := last_rad hm ha (by decide) hk
  have hv : ((R * (b * (2 * x + 3 * b))) ^ 512) ^ 3 ≤ S ^ 1024 * H ^ 5120 := by
    rw [pow_right_comm, mul_pow]
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul hr (Nat.pow_le_pow_left hl 3)) _).trans ?_
    rw [show 1024 = 2 * 512 by decide, show 5120 = 10 * 512 by decide,
      pow_mul S, pow_mul H 10, ← mul_pow]
    exact Nat.pow_le_pow_left (le_of_eq (by ring)) _
  have hh := Nat.pow_le_pow_left (last_height hf hm ha hb hab) 3
  rw [← pow_mul, mul_pow] at hh
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hp : 0 < H ^ 5120)
  change H ^ 1012 * H ^ 5120 ≤ _
  rw [← pow_add, mul_assoc]
  exact hh.trans (Nat.mul_le_mul_left _ hv)

end Steps.Four
