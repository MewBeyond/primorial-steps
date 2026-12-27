import Steps.BoxShelfCost

/-! Integer cancellation of the three margins. The coarse estimate has one spare power of m after raising to the thirtieth power. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X U V M Q N m P L : ℕ}

set_option exponentiation.threshold 60000

def Range (m N Q b : ℕ) :=
  Nat.factorial 253 ≤ N ∧ N^50000 ≤ m ∧ Q^10 ≤ m ∧ m ≤ N*Q^10 ∧ b^3 ≤ N*m^8

lemma Range.large (h : Range m N Q b) : 1024 ≤ N :=
  le_trans (by decide) ((Nat.factorial_le (by decide : 10 ≤ 253)).trans h.1)

lemma Range.positive (h : Range m N Q b) : 1 < N := lt_of_lt_of_le (by decide) h.large

lemma Range.save (h : Range m N Q b) {d : ℕ} (hd : d < 50000) : N^d < m :=
  ((Nat.pow_lt_pow_iff_right h.positive).mpr hd).trans_le h.2.1

lemma Range.long (h : Range m N Q b) : N ≤ m :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (h.save (by decide)).le

lemma Range.root (h : Range m N Q b) : N^4350 < Q^10 := by
  apply Nat.lt_of_mul_lt_mul_left (a:=N)
  rw [← pow_succ']
  exact (h.save (by decide)).trans_le h.2.2.2.1

lemma Range.ordered (h : Range m N Q b) : N ≤ Q := by
  apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
  exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt h.positive) (by decide : 10 ≤ 4350)).trans
    h.root.le

lemma Range.windows (h : Range m N Q b) : (N^4*Q)*N ≤ m := by
  have hq := h.positive.trans_le h.ordered
  calc
    _ ≤ (Q^4*Q)*Q := Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left h.ordered _)) h.ordered
    _ = Q^6 := by ring
    _ ≤ m := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) (by decide : 6 ≤ 10)).trans h.2.2.1

lemma Range.coarse (h : Range m N Q b) : N^3287*Q^546*b^83 < m^276 := by
  have hm : 0 < m := (Nat.zero_lt_of_lt h.positive).trans_le h.long
  apply (Nat.pow_lt_pow_iff_left (by decide : 15 ≠ 0)).mp
  calc
    _ = N^49305*(Q^10)^819*(b^3)^415 := by ring
    _ ≤ N^49305*m^819*(N*m^8)^415 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.2.2.1 _))
      (Nat.pow_le_pow_left h.2.2.2.2 _)
    _ = N^49720*m^819*(m^8)^415 := by ring
    _ < m*m^819*(m^8)^415 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (h.save (by decide)) (by positivity)) (by positivity)
    _ = _ := by ring

lemma Range.fine (h : Range m N Q b) : N^281*b^13 < m^30*Q^48 := by
  have hm : 0 < m := (Nat.zero_lt_of_lt h.positive).trans_le h.long
  have hq : 0 < Q := (Nat.zero_lt_of_lt h.positive).trans_le h.ordered
  apply (Nat.pow_lt_pow_iff_left (by decide : 15 ≠ 0)).mp
  calc
    _ = N^4215*(b^3)^65 := by ring
    _ ≤ N^4215*(N*m^8)^65 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.2.2.2.2 _)
    _ = m^450*(N^4280*m^70) := by ring
    _ ≤ m^450*(N^4280*(N*Q^10)^70) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.2.2.2.1 _))
    _ = m^450*(N^4350*Q^700) := by ring
    _ < m^450*(Q^20*Q^700) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right
      (h.root.trans_le (Nat.pow_le_pow_right hq (by decide))) (by positivity)) (by positivity)
    _ = _ := by ring


end

end Steps.Curve
