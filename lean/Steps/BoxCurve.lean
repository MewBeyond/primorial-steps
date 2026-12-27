import Steps.BoxScale

/-! An exact second difference for three integer points above a short horizontal interval. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {a b m N x y z p q u v w i j k Z H : ℕ}

def denom (x y z : ℕ) := x^2*y^2*z^2
def bend (a x y z p q : ℕ) := a*p*q*(p+q)*(x*y+x*z+y*z)
def inner (b j x z p q : ℕ) := (p+q)*(j*b)*x^2*z^2
def outer (b i k x y z p q : ℕ) := q*(i*b)*y^2*z^2+p*(k*b)*x^2*y^2

lemma weights (hy : y=x+p) (hz : z=y+q) :
    q*y^2*z^2+p*x^2*y^2 = (p+q)*x^2*z^2+p*q*(p+q)*(x*y+x*z+y*z) := by
  subst z y
  ring

lemma weighted (hy : y=x+p) (hz : z=y+q)
    (hi : a+i*b = u*x^2) (hj : a+j*b = v*y^2) (hk : a+k*b = w*z^2) :
    (q*u+p*w)*denom x y z + inner b j x z p q =
      ((p+q)*v)*denom x y z + bend a x y z p q + outer b i k x y z p q := by
  unfold denom inner bend outer
  linear_combination a * weights hy hz - q*y^2*z^2*hi - p*x^2*y^2*hk +
    (p+q)*x^2*z^2*hj

lemma unique_quotient {c d r s : ℕ} (h : c*m+r=d*m+s) (hr : r < m) (hs : s < m) :
    c = d := by
  rcases lt_trichotomy c d with he|he|he
  · have hh := Nat.mul_le_mul_right m (show c+1 ≤ d from he)
    rw [add_mul,one_mul] at hh
    omega
  · exact he
  · have hh := Nat.mul_le_mul_right m (show d+1 ≤ c from he)
    rw [add_mul,one_mul] at hh
    omega

lemma denom_lower (hy : x ≤ y) (hz : y ≤ z) : x^6 ≤ denom x y z := by
  rw [show x^6 = x^2*x^2*x^2 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _))
    (Nat.pow_le_pow_left (hy.trans hz) _)


end

end Steps.Box
