import Steps.CurveThin

/-! The modulus divides each transformed column after the fifth. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a b X : ℤ} {n : ℕ}

def tilt (X a : ℤ) (i j : ℕ) :=
  if j < 5 then (if i = j then 1 else 0)
  else (if i = j then 1 else 0) + (if i = j-1 then 2*X else 0) +
    (if i = j-2 then X^2 else 0) + (if i = j-5 then -a else 0)

def tilted (n : ℕ) (X a : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => tilt X a i.val j.val

lemma det_tilted (n : ℕ) (X a : ℤ) : (tilted n X a).det = 1 := by
  have ht : (tilted n X a).BlockTriangular id := by
    intro i j hij
    change j.val < i.val at hij
    change tilt _ _ _ _ = _
    simp only [tilt,if_neg (show i.val ≠ j.val by omega),if_neg (show i.val ≠ j.val-1 by omega),
      if_neg (show i.val ≠ j.val-2 by omega),if_neg (show i.val ≠ j.val-5 by omega),add_zero,ite_self]
  rw [det_of_upperTriangular ht]
  refine prod_eq_one fun i _ => ?_
  change tilt _ _ _ _ = _
  by_cases hi : i.val < 5
  · simp [tilt,hi]
  simp [tilt,hi,(show i.val ≠ i.val-1 by omega),(show i.val ≠ i.val-2 by omega),
    (show i.val ≠ i.val-5 by omega)]

lemma thin_sum {n j : ℕ} (hj : 5 ≤ j) (hn : j < n) (x y X a : ℤ) :
    ∑ i ∈ range n, thin x y i * tilt X a i j =
      thin x y j + thin x y (j-1)*(2*X) + thin x y (j-2)*X^2 +
      thin x y (j-5)*(-a) := by
  simp [tilt,not_lt.mpr hj,mul_add,sum_add_distrib,mul_ite,hn,
    (show j-1<n by omega),(show j-2<n by omega),(show j-5<n by omega)]


lemma thin_extract {j : ℕ} (hj : 5 ≤ j) (hn : j < n) (hn' : n ≤ 8)
    (x y X a : ℤ) :
    ∑ i ∈ range n, thin x y i * tilt X a i j =
      x^(j-5) * ((X+x)^2*(y+0)-a) := by
  rw [thin_sum hj hn]
  have : j ≤ 7 := by omega
  interval_cases j <;> norm_num [thin] <;> ring

def thinCols (n : ℕ) (b : ℤ) := ∏ j : Fin n, if j.val < 5 then 1 else b

theorem thin_multiple (hn : n ≤ 8)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    {w : Fin n → ι} (hw : ∀ i, w i ∈ S) : thinCols n b ∣ (narrow u y w).det := by
  have heq : (narrow u y w * tilted n X a).det = (narrow u y w).det := by
    rw [det_mul,det_tilted,mul_one]
  rw [← heq,det_apply']
  refine dvd_sum (fun σ _ => dvd_mul_of_dvd_right (prod_dvd_prod_of_dvd _ _ ?_) _)
  intro j _
  split_ifs with hj
  · exact one_dvd _
  simp only [Matrix.mul_apply,narrow,tilted,Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => thin (u (w (σ j))) (y (w (σ j))) i * tilt X a i j.val),
    thin_extract (le_of_not_gt hj) j.isLt hn]
  exact dvd_mul_of_dvd_right (he _ (hw _)) _

lemma one_thin (b : ℤ) : thinCols 6 b = b := by
  norm_num [thinCols,Fin.prod_univ_succ]

lemma three_thin (b : ℤ) : thinCols 8 b = b^3 := by
  norm_num [thinCols,Fin.prod_univ_succ]
  ring



end

end Steps.Curve
