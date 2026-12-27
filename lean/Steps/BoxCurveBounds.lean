import Steps.BoxCurve

/-! Both interpolation remainders are less than one after division by the common denominator. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {a b m N x y z p q u v w i j k Z H : ℕ}

lemma bend_bound (hx : 0 < x) (hy : y ≤ 2*x) (hz : z ≤ 2*x)
    (ha : a ≤ H) (hp : p+q ≤ Z) (hc : 24*H*Z^3 < x^4) :
    2*bend a x y z p q < x^6 := by
  have hl : x ≤ 2*x := by omega
  have hs : x*y+x*z+y*z ≤ (2*x)*(2*x)+(2*x)*(2*x)+(2*x)*(2*x) :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hl hy) (Nat.mul_le_mul hl hz))
      (Nat.mul_le_mul hy hz)
  calc
    _ ≤ 2*(H*Z*Z*Z*((2*x)*(2*x)+(2*x)*(2*x)+(2*x)*(2*x))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul ha (by omega)) (by omega)) hp) hs)
    _ = 24*H*Z^3*x^2 := by ring
    _ < x^4*x^2 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = x^6 := by ring

lemma strip_bound {c d e : ℕ} (hc : c ≤ m*b) (hd : d ≤ 2*x) (he : e ≤ 2*x) :
    p*c*d^2*e^2 ≤ p*(m*b)*(2*x)^2*(2*x)^2 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) (Nat.pow_le_pow_left hd _))
    (Nat.pow_le_pow_left he _)

lemma strip_cost (hx : 0 < x) (hp : p+q ≤ Z) (hc : 32*(m*b)*Z < x^2) :
    2*((p+q)*(m*b)*(2*x)^2*(2*x)^2) < x^6 := by
  calc
    _ ≤ 2*(Z*(m*b)*(2*x)^2*(2*x)^2) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)))
    _ = 32*(m*b)*Z*x^4 := by ring
    _ < x^2*x^4 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = x^6 := by ring

lemma inner_bound (hx : 0 < x) (hz : z ≤ 2*x) (hj : j < m)
    (hp : p+q ≤ Z) (hc : 32*(m*b)*Z < x^2) : 2*inner b j x z p q < x^6 :=
  (Nat.mul_le_mul_left 2 (strip_bound (Nat.mul_le_mul_right b hj.le)
    (show x ≤ 2*x by omega) hz)).trans_lt (strip_cost hx hp hc)

lemma outer_bound (hx : 0 < x) (hy : y ≤ 2*x) (hz : z ≤ 2*x)
    (hi : i < m) (hk : k < m) (hp : p+q ≤ Z) (hc : 32*(m*b)*Z < x^2) :
    2*outer b i k x y z p q < x^6 := by
  have hm := Nat.add_le_add (strip_bound (p:=q) (Nat.mul_le_mul_right b hi.le) hy hz)
    (strip_bound (p:=p) (Nat.mul_le_mul_right b hk.le) (show x ≤ 2*x by omega) hy)
  refine (Nat.mul_le_mul_left 2 hm).trans_lt (lt_of_eq_of_lt ?_ (strip_cost hx hp hc))
  ring


end

end Steps.Box
