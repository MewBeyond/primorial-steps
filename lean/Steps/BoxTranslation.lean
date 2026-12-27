import Steps.BoxMultiple
import Steps.BoxWeights

/-! Translate only those weighted columns for which the unweighted partner is present. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

def shift (T : ℤ) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) +
    (if 4 ≤ j.val ∧ j.val < 8 then if i.val = j.val-4 then -T else 0 else 0)

lemma det_shift (T : ℤ) : (shift T).det = 1 := by
  have ht : (shift T).BlockTriangular id := by
    intro i j hij
    change j.val < i.val at hij
    simp [shift,show i ≠ j by omega,show i.val ≠ j.val-4 by omega]
  rw [Matrix.det_of_upperTriangular ht]
  refine prod_eq_one fun i _ => ?_
  simp only [shift,Matrix.of_apply]
  split_ifs <;> omega

def adjusted (x t T : ℤ) (j : ℕ) :=
  if j < 8 then entry x (t-T) j else entry x t j

lemma apply_shift (x t T : ℤ) (j : Fin 10) :
    ∑ i : Fin 10, entry x t i.val * shift T i j = adjusted x t T j.val := by
  have he : ∑ i : Fin 10, entry x t i.val * (if i = j then (1:ℤ) else 0) =
      entry x t j.val := by simp
  simp only [shift,Matrix.of_apply,mul_add,sum_add_distrib,he]
  split_ifs with h
  · have h₀ : ¬ j.val < 4 := by omega
    rw [Fin.sum_univ_eq_sum_range
      (fun i => entry x t i * (if i = j.val-4 then -T else 0))]
    simp [mul_ite,show j.val-4 < 10 by omega,adjusted,h.2,entry,h₀,
      show j.val-4 < 4 by omega]
    ring
  by_cases hj : j.val < 8
  · simp [adjusted,hj,entry,show j.val < 4 by omega]
  simp [adjusted,hj]


end

end Steps.Box
