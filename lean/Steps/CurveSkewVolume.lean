import Steps.CurveSkew

/-! Archimedean estimate after shearing the auxiliary curve by the rational tangent. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {U V J W a b X T Z A C : ℤ} {F : Frame} {r d k n : ℕ}

def skewed (r d : ℕ) (T Z A C : ℤ) (u y : ι → ℤ) (w : Fin n → ι) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => skewTerm (u (w i)) (y (w i)) T Z A C r d k.val

lemma det_skewed (r d : ℕ) (T Z A C : ℤ) (u y : ι → ℤ) (w : Fin n → ι)
    (l : ℕ) (hl : ∀ k : Fin n, room r k.val ≤ l) :
    (skewed r d T Z A C u y w).det =
      (raw r u y w).det * ∏ k : Fin n, Z^min d (slots r k.val) := by
  induction d with
  | zero =>
    have hh : skewed r 0 T Z A C u y w = centered r l T u y w := by
      ext i k
      simp [skewed,skewTerm,centered,centeredTerm,min_eq_right (hl k)]
    rw [hh,det_centered]
    simp
  | succ d ih =>
    have he : skewed r (d+1) T Z A C u y w = skewed r d T Z A C u y w * skewMatrix r d n Z A C := by
      ext i k
      simp only [skewed,skewMatrix,of_apply,mul_apply]
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        skewTerm (u (w i)) (y (w i)) T Z A C r d j * skewOp r d Z A C j k.val)]
      exact (skew_sum r d _ _ _ _ _ _ k.isLt).symm
    rw [he,det_mul,det_skew_op,ih,mul_assoc,← prod_mul_distrib]
    refine congrArg (fun z => (raw r u y w).det * z) (prod_congr rfl fun k _ => ?_)
    by_cases hd : d < slots r k.val
    · simp only [if_pos hd,min_eq_left hd.le,min_eq_left (show d+1 ≤ slots r k.val from hd),pow_succ]
    simp only [if_neg hd,mul_one,show min (d+1) (slots r k.val) = min d (slots r k.val) by omega]

lemma skew_det (F : Frame) (T Z A C : ℤ) (u y : ι → ℤ) (w : Fin F.size → ι) :
    (skewed F.r F.s T Z A C u y w).det = (raw F.r u y w).det * Z^F.sloped := by
  rw [det_skewed F.r F.s T Z A C u y w F.s
    (fun k => (room_le _ _).trans (degrees (s:=F.s) (r:=F.r) k.isLt).1),prod_pow_eq_pow_sum]
  have ht : ∑ k : Fin F.size, min F.s (slots F.r k.val) = F.sloped :=
    sum_congr rfl (fun k _ => min_eq_right
      ((slots_le _ _).trans (degrees (s:=F.s) (r:=F.r) k.isLt).1))
  rw [ht]

lemma rest_sum (F : Frame) :
    (∑ k : Fin F.size, (room F.r k.val-slots F.r k.val)) = F.saved-F.sloped := by
  have h : (∑ k : Fin F.size, (room F.r k.val-slots F.r k.val))+
      (∑ k : Fin F.size, slots F.r k.val) = F.saved := by
    rw [← sum_add_distrib]
    simp only [Nat.sub_add_cancel (slots_room _ _),F.translated]
  exact Nat.eq_sub_of_add_eq h

lemma skew_major {x t : ℤ} (hx : |x| ≤ U) (ht : |residual Z A C x (t-T)| ≤ J)
    (hv : |t-T| ≤ V) (hw : |t| ≤ W) (h : slots r k ≤ d) :
    |skewTerm x t T Z A C r d k| ≤
      U^udeg r k*J^slots r k*V^(room r k-slots r k)*W^(vdeg r k-room r k) := by
  simp only [skewTerm,min_eq_right h,abs_mul,abs_pow]
  have hu := (abs_nonneg _).trans hx
  have hj := (abs_nonneg _).trans ht
  have hV := (abs_nonneg _).trans hv
  exact mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
    (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) hv _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) hw _) (by positivity) (by positivity)

lemma skew_size (F : Frame) (hx : ∀ i ∈ S, |u i| ≤ U)
    (ht : ∀ i ∈ S, |residual Z A C (u i) (y i-T)| ≤ J)
    (hv : ∀ i ∈ S, |y i-T| ≤ V) (hy : ∀ i ∈ S, |y i| ≤ W)
    (w : Fin F.size → ι) (hw : ∀ i, w i ∈ S) :
    |(raw F.r u y w).det * Z^F.sloped| ≤
      (F.size.factorial:ℤ)*U^F.totalU*J^F.sloped*V^(F.saved-F.sloped)*W^(F.totalV-F.saved) := by
  have hs (k : Fin F.size) : slots F.r k.val ≤ F.s :=
    (slots_le _ _).trans (degrees (s:=F.s) (r:=F.r) k.isLt).1
  have hb := det_columns (skewed F.r F.s T Z A C u y w)
    (fun k => U^udeg F.r k.val*J^slots F.r k.val*V^(room F.r k.val-slots F.r k.val)*
      W^(vdeg F.r k.val-room F.r k.val))
    (fun i k => skew_major (hx _ (hw i)) (ht _ (hw i)) (hv _ (hw i)) (hy _ (hw i)) (hs k))
  rw [skew_det F,prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,rest_sum F,F.untranslated,
    ← mul_assoc,← mul_assoc,← mul_assoc] at hb
  exact hb

theorem skew_drop (hx : ∀ i ∈ S, |u i| ≤ U)
    (ht : ∀ i ∈ S, |residual Z A C (u i) (y i-T)| ≤ J)
    (hv : ∀ i ∈ S, |y i-T| ≤ V) (hy : ∀ i ∈ S, |y i| ≤ W)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i)) (hz : 0 < Z)
    (h : (F.size.factorial:ℤ)*U^F.totalU*J^F.sloped*V^(F.saved-F.sloped)*W^(F.totalV-F.saved) <
      b^F.saved*Z^F.sloped) : dependent F.r F.size S u y := by
  intro w hw
  have hd := computed_multiple (n:=F.size) F.r F.s rfl he w hw
  have hh := vanish (mul_dvd_mul_right hd (Z^F.sloped)) ((skew_size F hx ht hv hy w hw).trans_lt h)
  exact (mul_eq_zero.mp hh).resolve_right (by positivity)

end

end Steps.Curve
