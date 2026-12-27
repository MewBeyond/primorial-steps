import Steps.FourBound
import Steps.Saturation

/-! Bounding the possible primitive shapes of a smaller step. -/

namespace Steps

open Nat

set_option exponentiation.threshold 4096

/-- Height bounds for order two and for all higher orders, respectively. -/
def squareBox (K m : ℕ) : ℕ := 81 ^ 511 * K * 2 ^ 512 * primorial m ^ 1024

def higherBox (K m : ℕ) : ℕ := (81 ^ 511 * K) ^ 3 * primorial m ^ 1024

lemma quadratic_box {m a b K : ℕ} (hf : IntegerABC K) (hm : 4 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (he : weight 2 m a b ^ 2 * b < primorial m ^ 2) : top m a b ^ 508 ≤ squareBox K m := by
  let S := weight 2 m a b
  have hs : 0 < S := weight_pos _ _ _ _
  have h₁ : S * b ^ 2 ≤ primorial m ^ 4 := by
    calc
      _ ≤ S ^ 4 * b ^ 2 :=
        Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hs (by decide : 1 ≤ 4))
      _ = (S ^ 2 * b) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ (primorial m ^ 2) ^ 2 := Nat.pow_le_pow_left he.le _
      _ = _ := by rw [← pow_mul]
  refine (Four.quadratic_bound hf hm ha hb hab).trans ?_
  have h₂ := Nat.pow_le_pow_left h₁ 256
  rw [← pow_mul] at h₂
  exact Nat.mul_le_mul_left _ h₂

lemma higher_box {m a b k K : ℕ} (hf : IntegerABC K) (hm : 4 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hk : 3 ≤ k)
    (he : weight k m a b ^ k * b < primorial m ^ k) : top m a b ^ 1012 ≤ higherBox K m := by
  have hh := (Nat.le_mul_of_pos_right _ hb).trans he.le
  have hv := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp hh
  exact (Four.higher_bound hf hm ha hb hab hk).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _))

lemma outside_low {m a b k : ℕ} (hm : 4 ≤ m) (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (hk : 2 ≤ k)
    (he : weight k m a b ^ k * b < primorial m ^ k) :
    m ^ 2 < top m a b := by
  by_contra! hh
  let g := weight k m a b ^ k
  have ht := (shape_least (k := k) (by omega : 2 ≤ m) ha hab).1
  have hg : 0 < g := ht.1
  have hc : (g * a).gcd (g * b) = g := by rw [Nat.gcd_mul_left, hab.gcd_eq_one, mul_one]
  have hl : ReducedCap m (g * a) (g * b) := by
    unfold ReducedCap
    rw [hc, Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg]
    exact hh
  exact he.not_ge ((low_minimum hk hm).2
    (show LowFits _ _ (g * b) from ⟨Nat.mul_pos hg hb, g * a, Nat.mul_pos hg ha, ht.2, hl⟩))

/-- Candidate parameters. The first part of this predicate contains no global hypothesis. -/
def Candidate (K m a b : ℕ) : Prop :=
  4 ≤ m ∧ ¬ABCSize K m ∧ 0 < a ∧ 0 < b ∧ a.Coprime b ∧ m ^ 2 < top m a b

lemma candidate_of_failure {m a b k K : ℕ} (hk' : 0 < K) (hf : IntegerABC K) (hm : 4 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hk : 2 ≤ k)
    (he : weight k m a b ^ k * b < primorial m ^ k) : Candidate K m a b := by
  refine ⟨hm, ?_, ha, hb, hab, outside_low hm ha hb hab hk he⟩
  intro hK
  exact he.not_ge ((minimum_criterion hk hm).mp (abc_minimum hk' hf hK hk) a b ha hb hab)

end Steps
