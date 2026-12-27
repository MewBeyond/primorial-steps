import Steps.CurveStep

/-! The coefficient matrix for each layer has determinant one. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

open Matrix

variable {j i k d n l r : ℕ}

def update (r d : ℕ) (X a : ℤ) (i k : ℕ) :=
  if d < depth r k then
    (if i = k then 1 else 0) + (if i = k-1 then 2*X else 0) +
      (if i = k-2 then X^2 else 0) + (if i = back r k then -a else 0)
  else if i = k then 1 else 0

def change (r d n : ℕ) (X a : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => update r d X a i.val k.val

lemma det_update (r d n : ℕ) (X a : ℤ) : (change r d n X a).det = 1 := by
  have ht : (change r d n X a).BlockTriangular id := by
    intro i k h
    change k.val < i.val at h
    change update _ _ _ _ _ _ = _
    by_cases hd : d < depth r k.val
    · obtain ⟨_,hk⟩ := step_index hd
      simp [update,hd,show i.val ≠ k.val by omega,show i.val ≠ k.val-1 by omega,
        show i.val ≠ k.val-2 by omega,show i.val ≠ back r k.val by omega]
    simp [update,hd,show i.val ≠ k.val by omega]
  rw [det_of_upperTriangular ht]
  refine prod_eq_one fun i _ => ?_
  change update _ _ _ _ _ _ = _
  by_cases hd : d < depth r i.val
  · obtain ⟨hi,hk⟩ := step_index hd
    simp [update,hd,show i.val ≠ i.val-1 by omega,show i.val ≠ i.val-2 by omega,
      show i.val ≠ back r i.val by omega]
  simp [update,hd]

lemma apply_update (r d : ℕ) (x t X a : ℤ) (hk : k < n) :
    ∑ i ∈ range n, lifted x t X a r d i * update r d X a i k =
      lifted x t X a r (d+1) k := by
  by_cases hd : d < depth r k
  · obtain ⟨_,hb⟩ := step_index hd
    rw [step_formula x t X a hd]
    simp [update,hd,mul_add,sum_add_distrib,mul_ite,hk,
      show k-1<n by omega,show k-2<n by omega,show back r k<n by omega]
  have hh : min (d+1) (depth r k) = min d (depth r k) := by omega
  simp [update,hd,mul_ite,hk,lifted,hh]


end

end Steps.Curve
