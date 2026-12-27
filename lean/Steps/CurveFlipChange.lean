import Steps.CurveMirror

/-! A triangular operation with diagonal coefficient equal to the square of the window origin. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Matrix

variable {j i k d n l r : ℕ}

def flipEntry (r d : ℕ) (X a : ℤ) (i k : ℕ) :=
  if d < depth r k then
    (if i = k then X^2 else 0) + (if i = k-1 then 2*X else 0) +
      (if i = k-2 then 1 else 0) + (if i = back r k then -a else 0)
  else if i = k then 1 else 0

def flipMatrix (r d n : ℕ) (X a : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => flipEntry r d X a i.val k.val

lemma det_flipEntry (r d n : ℕ) (X a : ℤ) : (flipMatrix r d n X a).det =
      ∏ k : Fin n, if d < depth r k.val then X^2 else 1 := by
  have ht : (flipMatrix r d n X a).BlockTriangular id := by
    intro i k h
    change k.val < i.val at h
    change flipEntry _ _ _ _ _ _ = _
    by_cases hd : d < depth r k.val
    · obtain ⟨_,hk⟩ := step_index hd
      simp [flipEntry,hd,show i.val ≠ k.val by omega,show i.val ≠ k.val-1 by omega,
        show i.val ≠ k.val-2 by omega,show i.val ≠ back r k.val by omega]
    simp [flipEntry,hd,show i.val ≠ k.val by omega]
  rw [det_of_upperTriangular ht]
  refine prod_congr rfl fun i _ => ?_
  change flipEntry _ _ _ _ _ _ = _
  by_cases hd : d < depth r i.val
  · obtain ⟨hi,hk⟩ := step_index hd
    simp [flipEntry,hd,show i.val ≠ i.val-1 by omega,show i.val ≠ i.val-2 by omega,
      show i.val ≠ back r i.val by omega]
  simp [flipEntry,hd]

lemma apply_flipEntry (r d : ℕ) (x t X a : ℤ) (hk : k < n) :
    ∑ i ∈ range n, flippedTerm x t X a r d i * flipEntry r d X a i k =
      flippedTerm x t X a r (d+1) k := by
  by_cases hd : d < depth r k
  · obtain ⟨_,hb⟩ := step_index hd
    rw [flipped_formula x t X a hd]
    simp [flipEntry,hd,mul_add,sum_add_distrib,mul_ite,hk,
      show k-1<n by omega,show k-2<n by omega,show back r k<n by omega]
  have hh : min (d+1) (depth r k) = min d (depth r k) := by omega
  simp [flipEntry,hd,mul_ite,hk,flippedTerm,hh]

end

end Steps.Curve
