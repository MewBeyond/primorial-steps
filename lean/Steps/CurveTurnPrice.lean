import Steps.CurveTurn

/-! The two strict monomial inequalities for Q of order m to the one fifteenth. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {S R : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M Q N m P B L : ℕ}

set_option exponentiation.threshold 60000

lemma Turn.coarse (h : Turn m N Q) (s : Scale m N B) :
    N^2126*B^83*Q^368 < m^55 := by
  have hb := s.pos
  have hq := s.start.trans_le h.ordered
  have hm := s.start.trans_le s.length
  have hs : B^4 ≤ m := (Nat.le_mul_of_pos_left _ (Nat.pow_pos s.start)).trans s.2.2.2
  have hb' : B^83 ≤ m^21 := by
    refine le_trans ?_ (Nat.pow_le_pow_left hs _)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hb (by decide)
  have hq' : Q^368 ≤ m^25 := by
    refine le_trans ?_ (Nat.pow_le_pow_left h.2.2.1 _)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hq (by decide)
  calc
    _ = N^2126*(B^83*Q^368) := mul_assoc _ _ _
    _ < m*(B^83*Q^368) := Nat.mul_lt_mul_of_pos_right (h.save (by decide)) (by positivity)
    _ ≤ m*(m^21*m^25) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hb' hq')
    _ = m^47 := by ring
    _ ≤ m^55 := Nat.pow_le_pow_right hm (by decide)

lemma Turn.fine (h : Turn m N Q) (s : Scale m N B) :
    N^138*B^13 < m^2*Q^20 := by
  have hq := s.start.trans_le h.ordered
  have hm := s.start.trans_le s.length
  have hs : B^4 ≤ m := (Nat.le_mul_of_pos_left _ (Nat.pow_pos s.start)).trans s.2.2.2
  apply (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    _ = N^552*(B^4)^13 := by ring
    _ ≤ N^552*m^13 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = N^552*m^8*m^5 := by ring
    _ ≤ N^552*m^8*(N*Q^15)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.2.2.2 _)
    _ = N^557*(m^8*Q^75) := by ring
    _ < Q^5*(m^8*Q^75) := Nat.mul_lt_mul_of_pos_right h.order (by positivity)
    _ = _ := by ring

lemma fluctuation_bound (h : Turn m N Q) (hb : m*B^2 ≤ b) :
    fluctuationWidth m N B P b (Q*N^3)*(m*P^2) ≤ N^8*Q*b := by
  have hn := Nat.zero_lt_of_lt h.up
  have hq := hn.trans_le h.ordered
  have ht : N^2 ≤ N^7*Q :=
    (Nat.pow_le_pow_right hn (by decide : 2 ≤ 7)).trans (Nat.le_mul_of_pos_right _ hq)
  refine (Nat.div_mul_le_self _ _).trans ?_
  calc
    _ = N^2*b+2*N^7*Q*(m*B^2) := by ring
    _ ≤ N^7*Q*b+2*N^7*Q*b := Nat.add_le_add (Nat.mul_le_mul_right _ ht) (Nat.mul_le_mul_left _ hb)
    _ = 3*(N^7*Q*b) := by ring
    _ ≤ N*(N^7*Q*b) := Nat.mul_le_mul_right _ (le_trans (by decide) h.high)
    _ = _ := by ring


end

end Steps.Curve
