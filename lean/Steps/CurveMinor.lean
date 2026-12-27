import Steps.CurveFrame
import Steps.BoxSize

/-! Cofactor identities for the enlarged array of monomials. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {U V M a b X : ℤ} {j i k d n l r : ℕ}

lemma raw_last (u y : ι → ℤ) (a : Fin n → ι) (z : ι) :
    (raw r u y (extend a z)).adjugate (Fin.last n) (Fin.last n) = (raw r u y a).det := by
  have he : (raw r u y (extend a z)).submatrix Fin.castSucc Fin.castSucc =
      raw r u y a := by
    ext i j
    simp only [submatrix_apply,raw,of_apply,extend,Fin.snoc_castSucc]
    rfl
  rw [adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_last,he,pow_add,
    ← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

lemma raw_row (u y : ι → ℤ) (a : Fin n → ι) (z t : ι) :
    (raw r u y (extend a z)).updateRow (Fin.last n)
      (fun j => mon (u t) (y t) r j.val) = raw r u y (extend a t) := by
  ext i j
  induction i using Fin.lastCases with
  | last => simp [raw,extend]
  | cast i => simp [raw,extend,Fin.castSucc_ne_last]

lemma raw_expansion (u y : ι → ℤ) (a : Fin n → ι) (z t : ι) :
    ∑ j : Fin (n+1), mon (u t) (y t) r j.val *
       (raw r u y (extend a z)).adjugate j (Fin.last n) = (raw r u y (extend a t)).det := by
  rw [← raw_row (r:=r) _ _ _ z t,← cramer_transpose_apply,cramer_eq_adjugate_mulVec,
      ← adjugate_transpose,mulVec,dotProduct]
  exact sum_congr rfl fun i _ => mul_comm _ _

variable {F : Frame}

lemma raw_entry (hm : (F.size:ℤ) ≤ M) {x t : ℤ} (hx : |x| ≤ M) (ht : |t| ≤ M) (hk : k < F.size) :
    |mon x t F.r k| ≤ M^F.degree := by
  have h := degrees (s:=F.s) (r:=F.r) (k:=k) hk
  refine (mon_le hx ht F.r k).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (F.one M hm) (by unfold Frame.degree Frame.horizontal;omega)

lemma raw_size (h : Fits S u y M) (hm : (F.size:ℤ) ≤ M) (hn : n < F.size) {w : Fin (n+1) → ι}
    (hw : ∀ i, w i ∈ S) (i j : Fin (n+1)) :
    |(raw F.r u y w).adjugate i j| ≤ M^F.height := by
  rw [adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have hm' := F.one M hm
  refine (det_uniform (B:=M^F.degree) ?_).trans ?_
  · intro k l
    have hv := h.2 _ (hw (j.succAbove k))
    exact raw_entry (F:=F) hm hv.1 hv.2 (by omega)
  have hb : (n.factorial:ℤ) ≤ M^n :=
    le_trans (by exact_mod_cast Nat.factorial_le_pow n : (n.factorial:ℤ) ≤ (n:ℤ)^n)
      (pow_le_pow_left₀ (by positivity) (by omega) _)
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ hm'
  unfold Frame.height
  nlinarith only [Nat.mul_le_mul_left F.degree hn.le,hn]


end

end Steps.Curve
