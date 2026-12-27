import Steps.BoxSpread

/-! The power 13 comes from nine powers of P and four remaining powers of B. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma mid_cost (s : Scale m N B)
    (hb : b ≤ m*B^2) (hb' : N^23*P^2*B^4 < b) :
    Nat.factorial 8*(P*N^2)^12*(spread m N B P b)^4 < b^2 := by
  let V := spread m N B P b
  have hn := s.start
  have hv : V*P^2 ≤ N^5*B^2 := spread_mid s hb
  have hf := (Nat.factorial_le (by decide : 8 ≤ 10)).trans s.big
  calc
    _ ≤ N*(P*N^2)^12*V^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)
    _ = N^25*P^4*(V*P^2)^4 := by ring
    _ ≤ N^25*P^4*(N^5*B^2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
    _ = N^45*(P^4*B^8) := by ring
    _ ≤ N^46*(P^4*B^8) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn (by decide))
    _ = (N^23*P^2*B^4)^2 := by ring
    _ < _ := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hb'

lemma large_cost (s : Scale m N B) (hs : Margin m N B) (hl : P ≤ B)
    (hb : m*B^2 ≤ b) (hb' : 0 < b) :
    Nat.factorial 10*(P*N^2)^21*(spread m N B P b)^4*(m*B^2/P^2)^2 < b^4 := by
  let V := spread m N B P b
  let W := m*B^2/P^2
  have hv : V*(m*P^2) ≤ N^5*b := spread_top s le_rfl hb
  have hw : W*P^2 ≤ m*B^2 := Nat.div_mul_le_self _ _
  refine Nat.lt_of_mul_lt_mul_right (a:=m^4) ?_
  calc
    _ ≤ N*(P*N^2)^21*V^4*W^2*m^4 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s.big)))
    _ = N^43*P^9*(V*(m*P^2))^4*(W*P^2)^2 := by ring
    _ ≤ N^43*B^9*(N^5*b)^4*(m*B^2)^2 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
        (Nat.pow_le_pow_left hv _)) (Nat.pow_le_pow_left hw _)
    _ = (N^63*B^13)*(b^4*m^2) := by ring
    _ < m^2*(b^4*m^2) := Nat.mul_lt_mul_of_pos_right (s.save hs (by decide) le_rfl)
      (by have := s.long; positivity)
    _ = _ := by ring


end

end Steps.Box
