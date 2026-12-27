import Steps.BoxTier
import Steps.CurveCost

/-! Parameters for the long box in a translated progression. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {S R : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M Q N m P B L : ℕ}

set_option exponentiation.threshold 60000

def Turn (m N Q : ℕ) :=
  Nat.factorial 253 ≤ N ∧ N^50000 ≤ m ∧ Q^15 ≤ m ∧ m ≤ N*Q^15

lemma Turn.high (h : Turn m N Q) : 253 ≤ N :=
  le_trans (by decide) ((Nat.factorial_le (by decide : 10 ≤ 253)).trans h.1)

lemma Turn.up (h : Turn m N Q) : 1 < N := lt_of_lt_of_le (by decide) h.high

lemma Turn.save (h : Turn m N Q) {d : ℕ} (hd : d < 50000) : N^d < m :=
  ((Nat.pow_lt_pow_iff_right h.up).mpr hd).trans_le h.2.1

lemma Turn.order (h : Turn m N Q) : N^557 < Q^5 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_left (a:=N) ?_
  rw [← pow_mul,← pow_succ',← pow_mul]
  exact (h.save (by decide)).trans_le h.2.2.2

lemma Turn.ordered (h : Turn m N Q) : N ≤ Q := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt h.up) (by decide : 5 ≤ 557)).trans h.order.le

lemma Turn.windows (h : Turn m N Q) : (N^4*Q)*N ≤ m := by
  have hq := h.up.trans_le h.ordered
  calc
    _ ≤ (Q^4*Q)*Q := Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left h.ordered _)) h.ordered
    _ = Q^6 := by ring
    _ ≤ m := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) (by decide : 6 ≤ 15)).trans h.2.2.1

lemma Turn.wide (h : Turn m N Q) (s : Scale m N B) (hl : P ≤ B)
    (hb : m*B^2 ≤ b) : span P Q N^5 < b*Q^5 := by
  have hq := (Nat.zero_lt_of_lt h.up).trans_le h.ordered
  calc
    _ = N^25*P^5*Q^5 := by unfold span;ring
    _ ≤ N^25*B^5*Q^5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hl _))
    _ = (N^25*B^3)*(B^2*Q^5) := by ring
    _ < m*(B^2*Q^5) := Nat.mul_lt_mul_of_pos_right (s.limit (by decide) (by decide))
      (by have := s.pos;positivity)
    _ ≤ b*Q^5 := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hb


end

end Steps.Curve
