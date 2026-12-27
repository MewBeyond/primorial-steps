import Steps.BoxNat

/-! Two exact cancellations give the general-modulus exponent. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N a b P V : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma shelf_six (hn : Nat.factorial 10 ≤ N) (hb : 0 < b)
    (hp : m^2*P^2 ≤ N^5*b) (h : N^180*b^13 ≤ m^30) :
    Nat.factorial 6*(P*N^2)^15 < b := by
  have hn' : 1 < N := lt_of_lt_of_le (by decide) hn
  have hf := (Nat.factorial_le (by decide : 6 ≤ 10)).trans hn
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=m^30) ?_
  calc
    _ = (Nat.factorial 6)^2*N^60*(m^2*P^2)^15 := by ring
    _ ≤ N^2*N^60*(N^5*b)^15 := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf _)) (Nat.pow_le_pow_left hp _)
    _ = N^137*b^15 := by ring
    _ < N^180*b^15 := Nat.mul_lt_mul_of_pos_right
      ((Nat.pow_lt_pow_iff_right hn').mpr (by decide)) (by positivity)
    _ = b^2*(N^180*b^13) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

lemma shelf_ten (hn : Nat.factorial 10 ≤ N) (hb : 0 < b)
    (hp : m^2*P^2 ≤ N^5*b) (hv : V*(m*P^2) ≤ N^2*b)
    (h : N^180*b^13 ≤ m^30) :
    Nat.factorial 10*(P*N^2)^21*V^6 < b^4 := by
  have hn' : 1 < N := lt_of_lt_of_le (by decide) hn
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=m^30) ?_
  calc
    _ = (Nat.factorial 10)^2*N^84*(V*(m*P^2))^12*(m^2*P^2)^9 := by ring
    _ ≤ N^2*N^84*(N^2*b)^12*(N^5*b)^9 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _))
        (Nat.pow_le_pow_left hv _)) (Nat.pow_le_pow_left hp _)
    _ = N^155*b^21 := by ring
    _ < N^180*b^21 := Nat.mul_lt_mul_of_pos_right
      ((Nat.pow_lt_pow_iff_right hn').mpr (by decide)) (by positivity)
    _ = (b^4)^2*(N^180*b^13) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h


end

end Steps.Box
