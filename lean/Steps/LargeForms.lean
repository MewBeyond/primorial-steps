import Steps.PositiveForms

/-! Uniform control of the large coordinate, with a saved linear
    factor in the other coordinate at odd indices. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

lemma grow_upper {q e a b u : ℕ} (hq : q ≤ 27*u^3) (he : e ≤ 8*u^3)
    (ha : a ≤ 2*u) (hb : b ≤ 48*u^4) (n : ℕ) :
    grow q e a b n ≤ size n*u^(3*n+1) := by
  unfold size
  induction n using Nat.twoStepInduction with
  | zero => simpa [grow] using ha
  | one => exact hb
  | more n h₀ h₁ =>
    simp only [grow]
    refine (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) h₁)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)) h₀)).trans_eq ?_
    rw [show 3*(n+2)+1=3*2+(3*n+1) by omega,show 3*(n+1)+1=3+(3*n+1) by omega,
      pow_add u 3,pow_add u (3*2),pow_mul]
    ring

lemma grow_narrow {q e a b u v : ℕ} (hv : v ≤ u) (hq : q ≤ 27*u^2*v) (he : e ≤ 8*u^3)
    (ha : a ≤ 2*u) (hb : b ≤ 48*u^3*v) (r : ℕ) :
    u*grow q e a b (2*r+1) ≤ size (2*r+1)*u^(3*(2*r+1)+1)*v := by
  have ht : q ≤ 27*u^3 := by
    rw [pow_succ,← mul_assoc]
    exact hq.trans (Nat.mul_le_mul_left _ hv)
  have hs : b ≤ 48*u^4 := by
    rw [pow_succ,← mul_assoc]
    exact hb.trans (Nat.mul_le_mul_left _ hv)
  induction r with
  | zero =>
    change u*b ≤ 48*u^4*v
    exact (Nat.mul_le_mul_left _ hb).trans_eq (by ring)
  | succ r ih =>
    let j := 2*r+1
    have h := grow_upper ht he ha hs (j+1)
    have hm : u*q ≤ 27*u^3*v := (Nat.mul_le_mul_left _ hq).trans_eq (by ring)
    rw [show 2*(r+1)+1=j+2 by unfold j;omega,grow,
      show u*((2*(j+1)+1)*q*grow q e a b (j+1)+gain (j+1)*e^2*grow q e a b j)=
        (2*(j+1)+1)*(u*q)*grow q e a b (j+1)+gain (j+1)*e^2*(u*grow q e a b j) by ring]
    refine (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) h)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)) ih)).trans_eq ?_
    change (2*(j+1)+1)*(27*u^3*v)*(size (j+1)*u^(3*(j+1)+1))+
      gain (j+1)*(8*u^3)^2*(size j*u^(3*j+1)*v) = size (j+2)*u^(3*(j+2)+1)*v
    rw [show size (j+2)=(2*(j+1)+1)*27*size (j+1)+gain (j+1)*8^2*size j by
      unfold size;simp only [grow]]
    rw [show 3*(j+2)+1=3*2+(3*j+1) by omega,show 3*(j+1)+1=3+(3*j+1) by omega,
      pow_add u 3,pow_add u (3*2),pow_mul]
    ring

end Steps.Spacing.Mark
