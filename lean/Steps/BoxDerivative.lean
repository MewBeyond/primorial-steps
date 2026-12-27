import Steps.BoxTier
import Steps.BoxCurve

/-! An exact first order approximation, with a quadratic remainder after clearing denominators. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N P B a b i j x z y t X U V Z K : ℕ}

def drift (z t x y : ℕ) : ℤ := (z:ℤ)*(y-t:ℤ)+2*t*(x-z:ℤ)

lemma drift_formula (hi : a+i*b = y*x^2) (hj : a+j*b = t*z^2) :
    drift z t x y*(x:ℤ)^2 = (z:ℤ)*b*(i-j:ℤ)+t*(x-z:ℤ)^2*(2*x+z:ℤ) := by
  have h₁ : (a:ℤ)+i*b = (y:ℤ)*x^2 := by exact_mod_cast hi
  have h₂ : (a:ℤ)+j*b = (t:ℤ)*z^2 := by exact_mod_cast hj
  unfold drift
  linear_combination -(z:ℤ)*h₁+(z:ℤ)*h₂

lemma drift_norm (hi : a+i*b = y*x^2) (hj : a+j*b = t*z^2)
    (hm : i < m) (hk : j < m) (hg : ((x:ℤ)-z).natAbs ≤ U)
    (hx : x ≤ m*P) (hz : z ≤ m*P) :
    (drift z t x y).natAbs*x^2 ≤ z*b*m+t*U^2*(3*m*P) := by
  have he := Int.natAbs_add_le ((z:ℤ)*b*(i-j:ℤ)) ((t:ℤ)*(x-z:ℤ)^2*(2*x+z:ℤ))
  rw [← drift_formula hi hj] at he
  have hc : (2*x+z:ℤ).natAbs ≤ 3*m*P := by
    rw [mul_assoc]
    omega
  have hd : ((i:ℤ)-j).natAbs ≤ m := by omega
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at he
  exact he.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hd)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _)) hc))

lemma drift_remainder (s : Scale m N B) (hb : B^2 ≤ b)
    (ht : t*P^2 ≤ m*B^2) (hz : m*P < z*N) :
    z*b*m+t*(P*N^2)^2*(3*m*P) ≤ N^6*z*b*m := by
  have hn : 4 ≤ N := le_trans (by decide) s.ten
  have hv := Nat.le_mul_of_pos_left (z*b*m) (Nat.pow_pos s.start : 0 < N^5)
  calc
    _ = z*b*m+3*N^4*(t*P^2)*(m*P) := by ring
    _ ≤ N^5*(z*b*m)+3*N^4*(m*b)*(z*N) := Nat.add_le_add hv (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _ hb))) hz.le)
    _ = 4*(N^5*z*b*m) := by ring
    _ ≤ N*(N^5*z*b*m) := Nat.mul_le_mul_right _ hn
    _ = _ := by ring


end

end Steps.Box
