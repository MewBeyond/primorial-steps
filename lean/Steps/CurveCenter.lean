import Steps.CurveShears
import Steps.CurveFlat

/-! A 253-column estimate with 1045 translated factors and 440 raw factors. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {U V W a b X T : ℤ} {j i k d n l r : ℕ}

def centered (r d : ℕ) (T : ℤ) (u y : ι → ℤ) (w : Fin n → ι) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => centeredTerm (u (w i)) (y (w i)) T r d k.val

lemma det_centered (r d : ℕ) (T : ℤ) (u y : ι → ℤ) (w : Fin n → ι) :
    (centered r d T u y w).det = (raw r u y w).det := by
  induction d with
  | zero => simp [centered,raw,mon,centeredTerm]
  | succ d ih =>
    have he : centered r (d+1) T u y w = centered r d T u y w * shears r d n T := by
      ext i k
      simp only [centered,shears,of_apply,mul_apply]
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        centeredTerm (u (w i)) (y (w i)) T r d j * shear r d T j k.val)]
      exact (shear_sum r d _ _ _ k.isLt).symm
    rw [he,det_mul,det_shears,mul_one,ih]

lemma term_major {x t : ℤ} (hx : |x| ≤ U) (ht : |t-T| ≤ V) (hw : |t| ≤ W)
    (h : room r k ≤ d) :
    |centeredTerm x t T r d k| ≤ U^udeg r k*V^room r k*W^(vdeg r k-room r k) := by
  simp only [centeredTerm,min_eq_right h,abs_mul,abs_pow]
  have hu := (abs_nonneg _).trans hx
  have hv := (abs_nonneg _).trans ht
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
    (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) hw _) (by positivity) (by positivity)

set_option exponentiation.threshold 4096

lemma centered_size (hx : ∀ i ∈ S, |u i| ≤ U) (ht : ∀ i ∈ S, |y i-T| ≤ V)
    (hy : ∀ i ∈ S, |y i| ≤ W) (w : Fin 253 → ι) (hw : ∀ i, w i ∈ S) :
    |(raw 12 u y w).det| ≤ (Nat.factorial 253:ℤ)*U^3003*V^1045*W^440 := by
  have hs (k : Fin 253) : room 12 k.val ≤ 10 :=
    (room_le _ _).trans (degrees (s:=10) (r:=12) k.isLt).1
  have hb := det_columns (centered 12 10 T u y w)
    (fun k => U^udeg 12 k.val*V^room 12 k.val*W^(vdeg 12 k.val-room 12 k.val))
    (fun i k => term_major (hx _ (hw i)) (ht _ (hw i)) (hy _ (hw i)) (hs k))
  rw [det_centered,prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,totals.1,room_total,remain_total,
    ← mul_assoc,← mul_assoc] at hb
  exact hb

theorem centered_drop (hx : ∀ i ∈ S, |u i| ≤ U) (ht : ∀ i ∈ S, |y i-T| ≤ V)
    (hy : ∀ i ∈ S, |y i| ≤ W) (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hv : (Nat.factorial 253:ℤ)*U^3003*V^1045*W^440 < b^1045) :
    dependent 12 253 S u y := by
  intro w hw
  have hd := computed_multiple (n:=253) 12 10 rfl he w hw
  rw [totals.2.2] at hd
  exact vanish hd ((centered_size hx ht hy w hw).trans_lt hv)


end

end Steps.Curve
