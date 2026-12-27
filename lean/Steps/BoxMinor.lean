import Steps.BoxRows

/-! Vanishing of every extended minor gives a bounded relation on all rows. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {u y : ι → ℤ} {n : ℕ}

def Flat (n : ℕ) (S : Finset ι) (u y : ι → ℤ) :=
  ∀ a : Fin n → ι, (∀ i, a i ∈ S) → (table u y a).det = 0

def extend (a : Fin n → ι) (z : ι) : Fin (n+1) → ι := Fin.snoc a z

lemma extend_mem {S : Finset ι} {a : Fin n → ι} (ha : ∀ i, a i ∈ S)
    {z : ι} (hz : z ∈ S) (i : Fin (n+1)) : extend a z i ∈ S := by
  induction i using Fin.lastCases with
  | last => simpa only [extend,Fin.snoc_last] using hz
  | cast i => simpa only [extend,Fin.snoc_castSucc] using ha i

lemma last_minor (u y : ι → ℤ) (a : Fin n → ι) (z : ι) :
    (table u y (extend a z)).adjugate (Fin.last n) (Fin.last n) = (table u y a).det := by
  have he : (table u y (extend a z)).submatrix Fin.castSucc Fin.castSucc =
      table u y a := by
    ext i j
    simp only [submatrix_apply,table,of_apply,extend,Fin.snoc_castSucc]
    rfl
  rw [adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_last,he,pow_add,
    ← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

lemma extend_row (u y : ι → ℤ) (a : Fin n → ι) (z t : ι) :
    (table u y (extend a z)).updateRow (Fin.last n)
      (fun j => entry (u t) (y t) j.val) = table u y (extend a t) := by
  ext i j
  induction i using Fin.lastCases with
  | last => simp [table,extend]
  | cast i => simp [table,extend,Fin.castSucc_ne_last]

lemma expansion (u y : ι → ℤ) (a : Fin n → ι) (z t : ι) :
    ∑ j : Fin (n+1), entry (u t) (y t) j.val *
       (table u y (extend a z)).adjugate j (Fin.last n) = (table u y (extend a t)).det := by
  rw [← extend_row _ _ _ z t,← cramer_transpose_apply,cramer_eq_adjugate_mulVec,
      ← adjugate_transpose,mulVec,dotProduct]
  exact sum_congr rfl fun i _ => mul_comm _ _


end

end Steps.Box
