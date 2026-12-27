import Steps.CurveTurnPrice

/-! Comparing the two translated determinant sizes to their respective divisors. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {S R : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M Q N m P B L : ℕ}

set_option exponentiation.threshold 60000

lemma high_first (h : Turn m N Q) (s : Scale m N B) (hl : P ≤ B) (hb : 0 < b)
    (hv : V*(m*P^2) ≤ N^8*Q*b) (hw : W*P^2 ≤ m*B^2) :
    N*span P Q N^273*V^95*W^40 < b^95 := by
  have hm := s.start.trans_le s.length
  refine Nat.lt_of_mul_lt_mul_right (a:=m^95) ?_
  unfold span
  calc
    _ = N^1366*Q^273*P^3*(V*(m*P^2))^95*(W*P^2)^40 := by ring
    _ ≤ N^1366*Q^273*B^3*(N^8*Q*b)^95*(m*B^2)^40 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
        (Nat.pow_le_pow_left hv _)) (Nat.pow_le_pow_left hw _)
    _ = (N^2126*B^83*Q^368)*(b^95*m^40) := by ring
    _ < m^55*(b^95*m^40) := Nat.mul_lt_mul_of_pos_right (h.coarse s) (by positivity)
    _ = _ := by ring

lemma high_coarse (h : Turn m N Q) (s : Scale m N B) (hl : P ≤ B) (hb : 0 < b)
    (hv : V*(m*P^2) ≤ N^8*Q*b) (hw : W*P^2 ≤ m*B^2) :
    Nat.factorial 253*span P Q N^3003*V^1045*W^440 < b^1045 := by
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_eq
    ((Nat.pow_lt_pow_iff_left (by decide : 11 ≠ 0)).mpr (high_first h s hl hb hv hw)) (by ring))
  have hf := h.1.trans (Nat.le_self_pow (by decide : 11 ≠ 0) _)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf))).trans_eq
    (by ring)

lemma high_fine (h : Turn m N Q) (s : Scale m N B) (hl : P ≤ B) (hb : 0 < b)
    (hv : V*(m*P^2) ≤ N^8*Q*b) (hw : W*P^2 ≤ m*B^2) :
    Nat.factorial 10*span P Q N^21*V^4*W^2 < b^4*Q^45 := by
  have hm := s.start.trans_le s.length
  have hq := s.start.trans_le h.ordered
  refine Nat.lt_of_mul_lt_mul_right (a:=m^4) ?_
  unfold span
  calc
    _ ≤ N*(P*Q*N^5)^21*V^4*W^2*m^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s.big)))
    _ = N^106*Q^21*P^9*(V*(m*P^2))^4*(W*P^2)^2 := by ring
    _ ≤ N^106*Q^21*B^9*(N^8*Q*b)^4*(m*B^2)^2 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
        (Nat.pow_le_pow_left hv _)) (Nat.pow_le_pow_left hw _)
    _ = (N^138*B^13)*(Q^25*b^4*m^2) := by ring
    _ < m^2*Q^20*(Q^25*b^4*m^2) := Nat.mul_lt_mul_of_pos_right (h.fine s) (by positivity)
    _ = _ := by ring


end

end Steps.Curve
