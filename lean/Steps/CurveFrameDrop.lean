import Steps.CurveCenter
import Steps.CurveFormula

/-! A choice of block parameters via closed sums of exponents. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

open Matrix
variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {U V W a b X T : ℤ} {F : Frame}

lemma frame_size (F : Frame) (hx : ∀ i ∈ S, |u i| ≤ U) (ht : ∀ i ∈ S, |y i-T| ≤ V)
    (hy : ∀ i ∈ S, |y i| ≤ W) (w : Fin F.size → ι) (hw : ∀ i, w i ∈ S) :
    |(raw F.r u y w).det| ≤ (F.size.factorial:ℤ)*U^F.totalU*V^F.saved*W^(F.totalV-F.saved) := by
  have hs (k : Fin F.size) : room F.r k.val ≤ F.s :=
    (room_le _ _).trans (degrees (s:=F.s) (r:=F.r) k.isLt).1
  have hb := det_columns (centered F.r F.s T u y w)
    (fun k => U^udeg F.r k.val*V^room F.r k.val*W^(vdeg F.r k.val-room F.r k.val))
    (fun i k => term_major (hx _ (hw i)) (ht _ (hw i)) (hy _ (hw i)) (hs k))
  rw [det_centered,prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,F.translated,F.untranslated,
    ← mul_assoc,← mul_assoc] at hb
  exact hb

theorem frame_drop (hx : ∀ i ∈ S, |u i| ≤ U) (ht : ∀ i ∈ S, |y i-T| ≤ V)
    (hy : ∀ i ∈ S, |y i| ≤ W) (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hv : (F.size.factorial:ℤ)*U^F.totalU*V^F.saved*W^(F.totalV-F.saved) < b^F.saved) :
    dependent F.r F.size S u y := by
  intro w hw
  have hd := computed_multiple (n:=F.size) F.r F.s rfl he w hw
  exact vanish hd ((frame_size F hx ht hy w hw).trans_lt hv)

theorem raw_drop (hx : ∀ i ∈ S, |u i| ≤ U) (ht : ∀ i ∈ S, |y i| ≤ V)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hv : (F.size.factorial:ℤ)*U^F.totalU*V^F.totalV < b^F.saved) :
    dependent F.r F.size S u y := by
  intro w hw
  have hd := computed_multiple (n:=F.size) F.r F.s rfl he w hw
  exact vanish hd ((det_size F.r hx ht w hw).trans_lt hv)


end

end Steps.Curve
