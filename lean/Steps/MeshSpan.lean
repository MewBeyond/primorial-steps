import Steps.MeshGroup
import Steps.MeshIndex
import Steps.MeshMove

/-! A polynomial block has length at most a constant times its left endpoint to power 1 minus 1/r. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


def spanConst (r : ℕ) := (r:ℝ)*2^(r-1)

variable {r j m : ℕ}

lemma width_bound (r : ℕ) (hj : 0 < j) :
    ((j:ℝ)+1)^r - (j:ℝ)^r ≤ spanConst r * (j:ℝ)^(r-1) := by
  have h : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hv := abs_pow_sub_pow_le ((j:ℝ)+1) (j:ℝ) r
  rw [add_sub_cancel_left,abs_one,one_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),max_eq_left (by linarith)] at hv
  refine (le_abs_self _).trans (hv.trans ?_)
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+1)
    (show (j:ℝ)+1 ≤ 2*j by linarith) (r-1)
  rw [mul_pow] at hh
  rw [spanConst,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

lemma inv_range (hr : 0 < r) : 0 < (1:ℝ)/r ∧ (1:ℝ)/r ≤ 1 :=
  ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by
    rw [one_mul]; exact_mod_cast hr)⟩

lemma power_span (hr : 0 < r) (hl : j^r ≤ m) :
    (j:ℝ)^(r-1) ≤ (m:ℝ)^(1-(1:ℝ)/r) := by
  have hp : 0 < (r:ℝ) := by positivity
  have he : (r:ℝ)*(1-(1:ℝ)/r) = ↑(r-1:ℕ) := by
    rw [Nat.cast_sub hr,Nat.cast_one,mul_sub,mul_one]
    field_simp
  have hv := Real.rpow_le_rpow (by positivity : 0 ≤ (j:ℝ)^r)
    (show (j:ℝ)^r ≤ (m:ℝ) by exact_mod_cast hl) (sub_nonneg.mpr (inv_range hr).2)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),he,Real.rpow_natCast] at hv
  exact hv


end

end Steps.Sampling
