import Steps.CurveThinSize

/-! Translate all three weighted columns and remove the rational tangent in two. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {U V J D A C T : ℤ}

def slope (D A C T : ℤ) (i j : ℕ) :=
  if 3 ≤ j ∧ j < 5 then
    (if i=j then D else 0)+(if i=j-2 then A else 0)+(if i=j-3 then C-D*T else 0)
  else (if i=j then 1 else 0)+(if j=5 ∧ i=2 then -T else 0)

def slopeMatrix (D A C T : ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => slope D A C T i.val j.val

lemma det_slope (D A C T : ℤ) : (slopeMatrix D A C T).det = D^2 := by
  have ht : (slopeMatrix D A C T).BlockTriangular id := by
    intro i j hij
    change j.val < i.val at hij
    simp [slopeMatrix,slope,show i.val ≠ j.val by omega,show i.val ≠ j.val-2 by omega,
      show i.val ≠ j.val-3 by omega,show ¬(j.val=5 ∧ i.val=2) by omega]
  rw [Matrix.det_of_upperTriangular ht]
  norm_num [slopeMatrix,slope,Fin.prod_univ_succ]
  ring

def tangentTerm (x t D A C T : ℤ) (j : ℕ) :=
  if j < 5 then thin x (D*(t-T)+A*x+C) j else thin x (t-T) j

lemma slope_step (x t D A C T : ℤ) {j : ℕ} (hj : j < 6) :
    ∑ i ∈ range 6, thin x t i*slope D A C T i j = tangentTerm x t D A C T j := by
  interval_cases j <;> norm_num [sum_range_succ,slope,tangentTerm,thin] <;> ring

lemma slope_bound {x t : ℤ} (hx : |x| ≤ U) (hy : |t-T| ≤ V)
    (ht : |D*(t-T)+A*x+C| ≤ J) (j : ℕ) :
    |tangentTerm x t D A C T j| ≤ (if j < 5 then thin U J j else thin U V j) := by
  unfold tangentTerm thin
  split_ifs
  all_goals first
    | rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hx _
    | rw [abs_mul,abs_pow];exact mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg _) hx _)
        (by positivity) ((abs_nonneg _).trans hy)
    | rw [abs_mul,abs_pow];exact mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) hx _)
        (by positivity) ((abs_nonneg _).trans ht)

lemma slope_columns (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i-T| ≤ V)
    (ht : ∀ i ∈ S, |D*(y i-T)+A*u i+C| ≤ J) {w : Fin 6 → ι} (hw : ∀ i, w i ∈ S)
    (i j : Fin 6) :
    |(narrow u y w * slopeMatrix D A C T) i j| ≤
      if j.val < 5 then thin U J j.val else thin U V j.val := by
  simp only [Matrix.mul_apply,narrow,slopeMatrix,Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun l => thin (u (w i)) (y (w i)) l * slope D A C T l j.val),slope_step _ _ _ _ _ _ j.isLt]
  exact slope_bound (hx _ (hw i)) (hy _ (hw i)) (ht _ (hw i)) _

lemma slope_cost (U V J : ℤ) :
    ∏ j : Fin 6, (if j.val < 5 then thin U J j.val else thin U V j.val) =
      U^6*J^2*V := by
  norm_num [Fin.prod_univ_succ,thin]
  ring

lemma slope_product (Z : Matrix (Fin 6) (Fin 6) ℤ)
    (h : ∀ i j, |Z i j| ≤ if j.val < 5 then thin U J j.val else thin U V j.val) :
    |Z.det| ≤ (Nat.factorial 6:ℤ)*U^6*J^2*V := by
  have ht := det_columns Z _ h
  rw [slope_cost,← mul_assoc,← mul_assoc] at ht
  exact ht

lemma slope_factor {d : ℕ} (Z H : Matrix (Fin d) (Fin d) ℤ) {D r : ℤ}
    (he : H.det = D^2) (h : |(Z*H).det| ≤ r) : |Z.det| * D^2 ≤ r := by
  rwa [Matrix.det_mul,he,abs_mul,abs_of_nonneg (sq_nonneg D)] at h

theorem slope_total (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i-T| ≤ V)
    (ht : ∀ i ∈ S, |D*(y i-T)+A*u i+C| ≤ J) {w : Fin 6 → ι} (hw : ∀ i, w i ∈ S)
    {R : ℤ} (hD : 0 < D) (hv : (Nat.factorial 6:ℤ)*U^6*J^2*V < R*D^2) :
    |(narrow u y w).det| < R := by
  have hh := slope_factor (narrow u y w) (slopeMatrix D A C T) (det_slope _ _ _ _)
    (slope_product _ (slope_columns hx hy ht hw))
  exact lt_of_mul_lt_mul_right (hh.trans_lt hv) (by positivity)

end

end Steps.Curve
