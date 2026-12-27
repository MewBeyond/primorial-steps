import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! Prime supports and products of divisors along a primitive progression. -/

namespace Steps

open Finset Nat

/-- The product of distinct prime divisors. -/
def rad (x : ℕ) : ℕ := ∏ p ∈ x.primeFactors, p

/-- Fullness at order k, including positivity. -/
def Full (k x : ℕ) : Prop := 0 < x ∧ ∀ p : ℕ, p.Prime → p ∣ x → p ^ k ∣ x

def Progression (k m N d : ℕ) : Prop := ∀ i : ℕ, i < m → Full k (N + i * d)

/-- S must contain every prime occurring simply in at least one term. -/
def Covers (m a b S : ℕ) : Prop :=
  ∀ i : ℕ, i < m → ∀ p : ℕ, p.Prime → p ∣ a + i * b → p ^ 2 ∣ a + i * b ∨ p ∣ S

def window (m : ℕ) : ℕ := primorial m * 2 ^ (m / 64)

def top (m a b : ℕ) : ℕ := a + (m - 1) * b

/-- A single marked line. The height is the last entry of a block. -/
def Marked (r u C : ℕ) : Prop :=
  ∀ x y : ℕ, 0 < y → y ≤ x → x.Coprime y →
    top r x y ^ u ≤ C * rad (∏ j ∈ range r, (x + j * y))

abbrev Split32 (C : ℕ) : Prop := Marked 32 29 C

lemma power_product {s : Finset ℕ} {k n : ℕ} (hp : ∀ p ∈ s, Nat.Prime p)
    (hd : ∀ p ∈ s, p ^ k ∣ n) : (∏ p ∈ s, p) ^ k ∣ n := by
  rw [← Finset.prod_pow]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    rw [prod_insert hn]
    have hs : ∀ q ∈ s, Nat.Prime q := fun q h => hp _ (mem_insert_of_mem h)
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hd _ (mem_insert_self _ _))
      (ih hs fun q h => hd _ (mem_insert_of_mem h))
    apply Nat.Coprime.prod_right
    intro q hq
    exact Nat.coprime_pow_primes _ _ (hp _ (mem_insert_self _ _)) (hs q hq)
      (fun e => hn (e.symm ▸ hq))

lemma rad_pos (x : ℕ) : 0 < rad x :=
  prod_pos fun _ hp => (prime_of_mem_primeFactors hp).pos

lemma rad_dvd_prod_rad {s : Finset ℕ} (f : ℕ → ℕ) :
    rad (∏ i ∈ s, f i) ∣ ∏ i ∈ s, rad (f i) := by
  apply prod_primes_dvd _ (fun _ h => (prime_of_mem_primeFactors h).prime)
  intro p hp
  have h := mem_primeFactors.mp hp
  obtain ⟨i, hi, hd⟩ := (h.1.prime.dvd_finset_prod_iff f).mp h.2.1
  have hpos : f i ≠ 0 := (Finset.prod_ne_zero_iff.mp h.2.2) i hi
  have hm : p ∈ (f i).primeFactors := mem_primeFactors.mpr ⟨h.1, hd, hpos⟩
  exact dvd_trans (show p ∣ rad (f i) from dvd_prod_of_mem _ hm) (dvd_prod_of_mem _ hi)

lemma rad_sq {x S : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x ∨ p ∣ S) :
    rad x ^ 2 ∣ x * x.gcd S := by
  apply power_product (fun _ t => prime_of_mem_primeFactors t)
  intro p hp
  have hd := dvd_of_mem_primeFactors hp
  rcases h p (prime_of_mem_primeFactors hp) hd with ht | ht
  · exact dvd_mul_of_dvd_left ht _
  · rw [sq]
    exact Nat.mul_dvd_mul hd (Nat.dvd_gcd hd ht)

/-- Combine the two overlapping subproducts. -/
lemma glue {x y v B r : ℕ} (hv : 0 < v) (hx : v * x ∣ B) (hy : v * y ∣ B)
    (hg : x.gcd y ∣ r) : v * x * y ∣ r * B := by
  apply Nat.dvd_of_mul_dvd_mul_left hv
  have h := Nat.mul_dvd_mul (Nat.mul_dvd_mul_left v hg) (Nat.lcm_dvd hx hy)
  rw [← Nat.gcd_mul_left, Nat.gcd_mul_lcm] at h
  convert h using 1 <;> ring

/-- Divisors z_i of primitive AP terms have a shared repetition budget.
The proof uses endpoints and overlapping intervals, with no valuation sums. -/
theorem product_budget {a b M : ℕ} (hab : a.Coprime b) (ha : 0 < a)
    (n : ℕ) (z : ℕ → ℕ) (hz : ∀ i ≤ n, z i ∣ a + i * b) (hM : ∀ i ≤ n, z i ∣ M) :
    (∏ i ∈ range (n + 1), z i) ∣ n.factorial * M := by
  induction n generalizing a z with
  | zero => simpa using hM 0 le_rfl
  | succ n ih =>
    have h₀ := ih hab ha z (fun i hi => hz _ (by omega)) (fun i hi => hM _ (by omega))
    have h₁ := ih (a := a + b) (Nat.coprime_add_self_left.mpr hab) (by omega)
      (fun i => z (i + 1))
      (fun i hi => by
        rw [show a + b + i * b = a + (i + 1) * b by ring]
        exact hz _ (by omega))
      (fun i hi => hM _ (by omega))
    have hx : z 0 ∣ a := by simpa using hz 0 (by omega)
    have hlast := hz (n + 1) le_rfl
    have hg : (z 0).gcd (z (n + 1)) ∣ n + 1 := by
      have hga := dvd_trans (Nat.gcd_dvd_left _ (z (n + 1))) hx
      have hgb := dvd_trans (Nat.gcd_dvd_right (z 0) _) hlast
      exact (Nat.Coprime.coprime_dvd_left hga hab).dvd_of_dvd_mul_right
        ((Nat.dvd_add_iff_right hga).mpr hgb)
    rw [prod_range_succ' z n] at h₀
    rw [prod_range_succ] at h₁
    rw [prod_range_succ z (n + 1), prod_range_succ' z n, factorial_succ, mul_assoc (n + 1)]
    refine glue ?_ h₀ h₁ hg
    apply prod_pos
    intro i hi
    exact Nat.pos_of_dvd_of_pos (hz (i + 1) (by simp at hi; omega)) (by omega)

end Steps
