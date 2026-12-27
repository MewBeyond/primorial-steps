import Steps.CurveFlipProduct

/-! The full translation allowance can use the exact index in place of a vertical difference. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {U V W a b X : ℤ} {F : Frame} {r d k n : ℕ}

lemma flipped_major {x t : ℤ} (hx : |x| ≤ U) (ht : |t| ≤ W)
    (hi : |(X+x)^2*t-a| ≤ V) (h : depth r k ≤ d) :
    |flippedTerm x t X a r d k| ≤
      U^other r k*W^(vdeg r k-depth r k)*V^depth r k := by
  simp only [flippedTerm,min_eq_right h,abs_mul,abs_pow]
  have hu := (abs_nonneg _).trans hx
  have hw := (abs_nonneg _).trans ht
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
    (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) hi _) (by positivity) (by positivity)

lemma flip_size (F : Frame) (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ W)
    (hi : ∀ i ∈ S, |(X+u i)^2*y i-a| ≤ V)
    (w : Fin F.size → ι) (hw : ∀ i, w i ∈ S) :
    |(raw F.r u y w).det * (X^2)^F.saved| ≤
      (F.size.factorial:ℤ)*U^F.totalU*V^F.saved*W^(F.totalV-F.saved) := by
  have hs (k : Fin F.size) : depth F.r k.val ≤ F.s :=
    (depth_le _ _).trans (degrees (s:=F.s) (r:=F.r) k.isLt).1
  have hb := det_columns (flipped F.r F.s X a u y w)
    (fun k => U^other F.r k.val*W^(vdeg F.r k.val-depth F.r k.val)*(V)^depth F.r k.val)
    (fun i k => flipped_major (hx _ (hw i)) (hy _ (hw i)) (hi _ (hw i)) (hs k))
  rw [flip_det F,prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,other_sum,remain_depth,
    show (∑ k : Fin F.size, depth F.r k.val) = F.saved by rfl] at hb
  exact hb.trans_eq (by ring)

theorem exact_size (F : Frame) (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ W)
    (hi : ∀ i ∈ S, |(X+u i)^2*y i-a| ≤ V) (hX : 0 < X)
    {w : Fin F.size → ι} (hw : ∀ i, w i ∈ S) :
    |(raw F.r u y w).det| * (X^2)^F.saved ≤
      (F.size.factorial:ℤ)*U^F.totalU*V^F.saved*W^(F.totalV-F.saved) := by
  have hb := flip_size F hx hy hi w hw
  rw [abs_mul,abs_of_pos (by positivity : 0 < (X^2)^F.saved)] at hb
  exact hb

theorem exact_drop (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ W)
    (hi : ∀ i ∈ S, |(X+u i)^2*y i-a| ≤ V) (hX : 0 < X)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hv : (F.size.factorial:ℤ)*U^F.totalU*V^F.saved*W^(F.totalV-F.saved) < (b*X^2)^F.saved) :
    dependent F.r F.size S u y := by
  intro w hw
  have hd := computed_multiple (n:=F.size) F.r F.s rfl he w hw
  rw [mul_pow] at hv
  refine vanish hd (lt_of_mul_lt_mul_right ?_ (by positivity : 0 ≤ (X^2)^F.saved))
  exact (exact_size F hx hy hi hX hw).trans_lt hv

end

end Steps.Curve
