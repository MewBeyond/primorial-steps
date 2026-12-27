import Steps.CurveFlipChange

/-! Compare the determinant before and after the order reversal and substitutions. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {U V W a b X : ℤ} {F : Frame} {r d k n : ℕ}

def flipped (r d : ℕ) (X a : ℤ) (u y : ι → ℤ) (w : Fin n → ι) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => flippedTerm (u (w i)) (y (w i)) X a r d k.val

lemma det_flipped (r d : ℕ) (X a : ℤ) (u y : ι → ℤ) (w : Fin n → ι) :
    (flipped r d X a u y w).det =
      (flipped r 0 X a u y w).det * ∏ k : Fin n, (X^2)^min d (depth r k.val) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he : flipped r (d+1) X a u y w = flipped r d X a u y w * flipMatrix r d n X a := by
      ext i k
      simp only [flipped,flipMatrix,of_apply,mul_apply]
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        flippedTerm (u (w i)) (y (w i)) X a r d j * flipEntry r d X a j k.val)]
      exact (apply_flipEntry r d _ _ _ _ k.isLt).symm
    rw [he,det_mul,det_flipEntry,ih,mul_assoc,← prod_mul_distrib]
    refine congrArg (fun z => (flipped r 0 X a u y w).det * z) (prod_congr rfl fun k _ => ?_)
    by_cases hd : d < depth r k.val
    · simp only [if_pos hd,min_eq_left hd.le,min_eq_left (show d+1 ≤ depth r k.val from hd),pow_succ]
    simp only [if_neg hd,mul_one,show min (d+1) (depth r k.val) = min d (depth r k.val) by omega]

lemma depth_le (r k : ℕ) : depth r k ≤ vdeg r k := min_le_left _ _

lemma flip_initial (F : Frame) (X a : ℤ) (u y : ι → ℤ) (w : Fin F.size → ι) :
    flipped F.r 0 X a u y w = (raw F.r u y w).submatrix (Equiv.refl _) (mirrorPerm F) := by
  ext i k
  change flippedTerm (u (w i)) (y (w i)) X a F.r 0 k.val =
    mon (u (w i)) (y (w i)) F.r (mirror F.r k.val)
  simp [flippedTerm,mon,(mirror_pair _ _).1,(mirror_pair _ _).2]

lemma flip_det (F : Frame) (X a : ℤ) (u y : ι → ℤ) (w : Fin F.size → ι) :
    |(flipped F.r F.s X a u y w).det| = |(raw F.r u y w).det * (X^2)^F.saved| := by
  rw [det_flipped,prod_pow_eq_pow_sum,flip_initial,abs_mul,abs_det_submatrix_equiv_equiv,abs_mul]
  have ht : ∑ k : Fin F.size, min F.s (depth F.r k.val) = F.saved :=
    sum_congr rfl (fun k _ => min_eq_right
      ((depth_le _ _).trans (degrees (s:=F.s) (r:=F.r) k.isLt).1))
  rw [ht]

lemma other_sum (F : Frame) :
    (∑ k : Fin F.size, other F.r k.val) = F.totalU := by
  refine Eq.trans ?_ (Equiv.sum_comp (mirrorPerm F) (fun k : Fin F.size => udeg F.r k.val))
  refine sum_congr rfl fun k _ => ?_
  exact (mirror_pair F.r k.val).2.symm

lemma remain_depth (F : Frame) :
    (∑ k : Fin F.size, (vdeg F.r k.val-depth F.r k.val)) = F.totalV-F.saved := by
  have h : (∑ k : Fin F.size, (vdeg F.r k.val-depth F.r k.val))+
      F.saved = F.totalV := by
    rw [Frame.saved,← sum_add_distrib]
    simp only [Nat.sub_add_cancel (depth_le _ _),Frame.totalV]
  exact Nat.eq_sub_of_add_eq h

end

end Steps.Curve
