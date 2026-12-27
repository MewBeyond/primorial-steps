import Steps.CurveFunction

/-! Passing an integral congruence through the determinant. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

open Matrix

variable {ι : Type} {p : ℤ} {f g : ι → ℤ}

lemma sum_respects (s : Finset ι) (h : ∀ i, f i ≡ g i [ZMOD p]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD p] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

lemma prod_respects (s : Finset ι) (h : ∀ i, f i ≡ g i [ZMOD p]) :
    ∏ i ∈ s, f i ≡ ∏ i ∈ s, g i [ZMOD p] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i).mul ih

lemma det_respects {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j, A i j ≡ B i j [ZMOD p]) (hd : p ∣ A.det) : p ∣ B.det := by
  have he : A.det ≡ B.det [ZMOD p] := by
    rw [det_apply',det_apply']
    exact sum_respects _ (fun σ =>
      (prod_respects _ (fun i => h (σ i) i)).mul_left _)
  exact Int.modEq_zero_iff_dvd.mp (he.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))


end

end Steps.Curve
