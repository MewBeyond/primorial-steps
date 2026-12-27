import Steps.RowExtension

/-! From a gain at the pair to a saving at a length-dependent exponent. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing

lemma rest_cost {x n u v L T C H D k : ℕ} (hx : 0 < x)
    (hs : 2^n*x^u ≤ H*(D^k)^v) (ht : T*D^k ≤ C*x^L) :
    2^n*T^v ≤ H*C^v*x^(L*v-u) := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hx u)
  calc
    _ = (2^n*x^u)*T^v := by ring
    _ ≤ H*(D^k)^v*T^v := Nat.mul_le_mul_right _ hs
    _ = H*(T*D^k)^v := by rw [mul_pow];ring
    _ ≤ H*(C*x^L)^v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = H*C^v*x^(L*v) := by rw [mul_pow,pow_mul x,← mul_assoc]
    _ ≤ _ := by
      rw [mul_assoc (H*_),← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))

lemma final_cost {v E k n T A X x z : ℕ} (hk : 0 < k)
    (h : 2^n*T^v ≤ A*x^E) (hx : T^k*x ≤ X) (hz : z ≤ 2*T^k) :
    2^n*z^(k*E+v) ≤ 2^(k*E+v)*A^k*X^(k*E) := by
  have h₁ := (Nat.mul_le_mul_right ((T^v)^k) (Nat.le_pow hk (a := 2^n))).trans
    (by rw [← mul_pow];exact Nat.pow_le_pow_left h k : (2^n)^k*(T^v)^k ≤ (A*x^E)^k)
  rw [pow_right_comm T v,mul_pow A,pow_right_comm x E,← pow_mul x] at h₁
  calc
    _ ≤ 2^n*(2*T^k)^(k*E+v) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _)
    _ = 2^(k*E+v)*(T^k)^(k*E)*(2^n*(T^k)^v) := by
      rw [mul_pow,pow_add (T^k)];ring
    _ ≤ 2^(k*E+v)*(T^k)^(k*E)*(A^k*x^(k*E)) := Nat.mul_le_mul_left _ h₁
    _ = 2^(k*E+v)*A^k*(T^k*x)^(k*E) := by rw [mul_pow (T^k)];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)

end Steps.Tree
