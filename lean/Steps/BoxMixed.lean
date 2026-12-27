import Steps.BoxTranslation
import Steps.BoxAlternate

/-! Pay for the full vertical range only twice and the translated range four times. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a b X T U V W : ℤ}

lemma mixed_entry {x t : ℤ} (hx : |x| ≤ U) (hy : |t-T| ≤ V) (ht : |t| ≤ W) (j : ℕ) :
    |adjusted x t T j| ≤ (if j < 8 then entry U V j else entry U W j) := by
  unfold adjusted entry
  split_ifs
  all_goals first
    | rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hx _
    | rw [abs_mul,abs_pow];exact mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg _) hx _)
        (by positivity) ((abs_nonneg _).trans hy)
    | rw [abs_mul,abs_pow];exact mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) hx _)
        (by positivity) ((abs_nonneg _).trans ht)

lemma mixed_cost (U V W : ℤ) :
    ∏ j : Fin 10, (if j.val < 8 then entry U V j.val else entry U W j.val) =
      U^21*V^4*W^2 := by
  norm_num [Fin.prod_univ_succ,entry]
  ring

lemma shift_entry (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i-T| ≤ V)
    (ht : ∀ i ∈ S, |y i| ≤ W) {w : Fin 10 → ι} (hw : ∀ i, w i ∈ S) (i j : Fin 10) :
    |(table u y w * shift T) i j| ≤ if j.val < 8 then entry U V j.val else entry U W j.val := by
  simp only [Matrix.mul_apply,table,Matrix.of_apply]
  rw [apply_shift]
  exact mixed_entry (hx _ (hw i)) (hy _ (hw i)) (ht _ (hw i)) _

lemma mixed_matrix (A : Matrix (Fin 10) (Fin 10) ℤ)
    (h : ∀ i j, |A i j| ≤ if j.val < 8 then entry U V j.val else entry U W j.val) :
    |A.det| ≤ (Nat.factorial 10:ℤ)*U^21*V^4*W^2 := by
  have hb := det_columns A _ h
  rw [mixed_cost,← mul_assoc,← mul_assoc] at hb
  exact hb

lemma det_preserve {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (h : B.det = 1) :
    (A*B).det = A.det := by rw [Matrix.det_mul,h,mul_one]

lemma mixed_bound (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i-T| ≤ V)
    (ht : ∀ i ∈ S, |y i| ≤ W) {w : Fin 10 → ι} (hw : ∀ i, w i ∈ S) :
    |(table u y w).det| ≤ (Nat.factorial 10:ℤ)*U^21*V^4*W^2 := by
  exact le_trans (le_of_eq (congrArg (fun z : ℤ => |z|) (det_preserve (table u y w) (shift T) (det_shift T)).symm))
    (mixed_matrix _ (shift_entry hx hy ht hw))

theorem mixed_zero (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i-T| ≤ V)
    (ht : ∀ i ∈ S, |y i| ≤ W) (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hv : (Nat.factorial 10:ℤ)*U^21*V^4*W^2 < b^4) : Flat 10 S u y := by
  intro w hw
  have hd := multiple (by decide) (.inr rfl) he hw
  rw [four_cols] at hd
  exact vanish hd ((mixed_bound hx hy ht hw).trans_lt hv)


end

end Steps.Box
