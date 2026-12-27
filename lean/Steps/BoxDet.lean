import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! Integer determinant bounds, and cancellation using the adjugate. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {n : ℕ}

lemma det_columns (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ)
    (h : ∀ i j, |M i j| ≤ v j) :
    |M.det| ≤ (n.factorial:ℤ) * ∏ j, v j := by
  rw [det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht (σ : Equiv.Perm (Fin n)) :
      |((↑(Equiv.Perm.sign σ) : ℤ):ℤ) * ∏ i, M (σ i) i| ≤ ∏ j, v j := by
    have hs : |(↑(Equiv.Perm.sign σ) : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
    rw [abs_mul,hs,one_mul,Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)
  have hg := sum_le_sum (s:=univ) (fun i _ => ht i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin] at hg
  simpa only [Int.cast_id] using hg

lemma det_uniform {M : Matrix (Fin n) (Fin n) ℤ} {B : ℤ}
    (h : ∀ i j, |M i j| ≤ B) : |M.det| ≤ (n.factorial:ℤ)*B^n := by
  simpa using det_columns M (fun _ => B) h

lemma det_cancel {M : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} {d : ℤ}
    (h : ∀ i, d ∣ (M *ᵥ v) i) (k : Fin n) : d ∣ M.det * v k := by
  have hv : M.adjugate *ᵥ (M *ᵥ v) = M.det • v := by
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  change d ∣ (M.det • v) k
  rw [← hv,mulVec,dotProduct]
  exact dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _

lemma det_kill {M : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ}
    (h : ∀ i, (M *ᵥ v) i = 0) (k : Fin n) (hk : v k ≠ 0) : M.det = 0 :=
  (mul_eq_zero.mp (zero_dvd_iff.mp (det_cancel (d:=0)
    (fun i => zero_dvd_iff.mpr (h i)) k))).resolve_right hk


end

end Steps.Box
