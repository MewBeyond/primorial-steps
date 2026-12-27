import Steps.BoxPoly

/-! An integral unipotent change of columns extracts the modulus from every column after the sixth. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

def weight (X T a : ℤ) (i j : ℕ) :=
  if j < 6 then (if i = j then 1 else 0)
  else (if i = j then 1 else 0) + (if i = j-1 then 2*X else 0) +
    (if i = j-2 then X^2 else 0) + (if i = j-6 then T*X^2-a else 0) +
    (if i = j-5 then 2*T*X else 0) + (if i = j-4 then T else 0)

def changeCols (n : ℕ) (X T a : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => weight X T a i.val j.val

lemma det_change (n : ℕ) (X T a : ℤ) : (changeCols n X T a).det = 1 := by
  have ht : (changeCols n X T a).BlockTriangular id := by
    intro i j hij
    change j.val < i.val at hij
    change weight _ _ _ _ _ = _
    simp only [weight,if_neg (show i.val ≠ j.val by omega),if_neg (show i.val ≠ j.val-1 by omega),
      if_neg (show i.val ≠ j.val-2 by omega),if_neg (show i.val ≠ j.val-6 by omega),
      if_neg (show i.val ≠ j.val-5 by omega),if_neg (show i.val ≠ j.val-4 by omega),add_zero,ite_self]
  rw [det_of_upperTriangular ht]
  refine prod_eq_one fun i _ => ?_
  change weight _ _ _ _ _ = _
  by_cases hi : i.val < 6
  · simp [weight,hi]
  simp [weight,hi,(show i.val ≠ i.val-1 by omega),(show i.val ≠ i.val-2 by omega),
    (show i.val ≠ i.val-6 by omega),(show i.val ≠ i.val-5 by omega),(show i.val ≠ i.val-4 by omega)]

lemma row_extract {n j : ℕ} (hj : 6 ≤ j) (hn : j < n) (x y X T a : ℤ) :
    ∑ i ∈ range n, entry x y i * weight X T a i j =
      entry x y j + entry x y (j-1)*(2*X) + entry x y (j-2)*X^2 +
      entry x y (j-6)*(T*X^2-a) + entry x y (j-5)*(2*T*X) + entry x y (j-4)*T := by
  simp [weight,not_lt.mpr hj,mul_add,sum_add_distrib,mul_ite,hn,
    (show j-1<n by omega),(show j-2<n by omega),(show j-6<n by omega),
    (show j-5<n by omega),(show j-4<n by omega)]


end

end Steps.Box
