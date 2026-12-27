import Steps.ListValue

/-! All finite inputs for the short Hermite substitutions. -/

namespace Steps.Coeffs

open Nat Polynomial
open scoped Classical

def Data (r k : ℕ) (s b D w a : ℤ) (c : ℕ) (f t u v : List ℤ) : Prop :=
  s ≠ 0 ∧ D ≠ 0 ∧
  lastOK ((r-1)*(k-1)) f = true ∧ lastOK (k*((r-1)*(k-1))-1) u = true ∧
  raw 0 (times (power (minusOne 1) k) f) = -s ∧
  diff (times (power (minusOne 1) k) f) = times [a] (power (minusOne r) (k-1)) ∧
  plus [0,D] (times f t) = u ∧ diff u = times v (power f (k-1)) ∧
  residue c (D*(s*b^k)) u = D*w ∧ residue w (s*b^k) f = 0

lemma conversion {f t u v : List ℤ} {D : ℤ} {k : ℕ} (hd : D ≠ 0)
    (hu : plus [0,D] (times f t) = u) (hv : diff u = times v (power f (k-1))) :
    poly f ∣ lift u D-X ∧ poly f ^ (k-1) ∣ derivative (lift u D) := by
  have hd' : (D:ℚ) ≠ 0 := by exact_mod_cast hd
  have hh := congrArg poly hu
  rw [sum,product,poly,single,Int.cast_zero,map_zero,zero_add] at hh
  have h₁ := congrArg poly hv
  rw [differentiated,product,powers] at h₁
  constructor
  · refine ⟨C (D:ℚ)⁻¹*poly t,?_⟩
    rw [lift,← hh]
    have h₂ : C (D:ℚ)⁻¹*C (D:ℚ) = 1 := by rw [← map_mul,inv_mul_cancel₀ hd',map_one]
    linear_combination X*h₂
  refine ⟨C (D:ℚ)⁻¹*poly v,?_⟩
  rw [lift,derivative_mul,derivative_C,h₁]
  ring

lemma degrees {u : List ℤ} {D : ℤ} {n : ℕ} (hd : D ≠ 0)
    (h : lastOK n u = true) : (lift u D).natDegree = n := by
  rw [lift,natDegree_C_mul (inv_ne_zero (by exact_mod_cast hd)),(degree h).2]

end Steps.Coeffs
