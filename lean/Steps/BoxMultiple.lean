import Steps.BoxTriangular

/-! Divisibility by a power of the whole modulus, including non-squarefree moduli. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a b X T : ℤ} {n : ℕ}

lemma extract {j : ℕ} (hj : 6 ≤ j) (hn : j < n) (hn' : n ≤ 10)
    (ht : n ≤ 8 ∨ T = 0) (x y X a : ℤ) :
    ∑ i ∈ range n, entry x y i * weight X T a i j =
      x^(j-6) * ((X+x)^2*(y+T)-a) := by
  rw [row_extract hj hn]
  rcases ht with hn₈|rfl
  · have : j ≤ 7 := by omega
    interval_cases j <;> norm_num [entry] <;> ring
  have : j ≤ 9 := by omega
  interval_cases j <;> norm_num [entry] <;> ring

def powerCols (n : ℕ) (b : ℤ) := ∏ j : Fin n, if j.val < 6 then 1 else b

theorem multiple (hn : n ≤ 10) (ht : n ≤ 8 ∨ T = 0)
    (he : ∀ i ∈ S, equation a b X T (u i) (y i))
    {w : Fin n → ι} (hw : ∀ i, w i ∈ S) : powerCols n b ∣ (table u y w).det := by
  have heq : (table u y w * changeCols n X T a).det = (table u y w).det := by
    rw [det_mul,det_change,mul_one]
  rw [← heq,det_apply']
  refine dvd_sum (fun σ _ => dvd_mul_of_dvd_right (prod_dvd_prod_of_dvd _ _ ?_) _)
  intro j _
  split_ifs with hj
  · exact one_dvd _
  simp only [Matrix.mul_apply,table,changeCols,Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => entry (u (w (σ j))) (y (w (σ j))) i * weight X T a i j.val),
    extract (le_of_not_gt hj) j.isLt hn ht]
  exact dvd_mul_of_dvd_right (he _ (hw _)) _

lemma two_cols (b : ℤ) : powerCols 8 b = b^2 := by
  norm_num [powerCols,Fin.prod_univ_succ]
  ring

lemma four_cols (b : ℤ) : powerCols 10 b = b^4 := by
  norm_num [powerCols,Fin.prod_univ_succ]
  ring


end

end Steps.Box
