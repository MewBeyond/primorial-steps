import Steps.ReturnDouble
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Two ways of paying for repeated local obstructions. -/

namespace Steps.Returns

open Finset
open scoped Classical BigOperators

noncomputable section

open Real
variable {x y e k : ℝ}

lemma many_failure (hy : 0 < y) (hl : 0 ≤ log y) (hx : 0 < x) (hk : y ≤ 4*k*log y)
    (hm : k*(x/(4608*y^2)) ≤ 2*e) : x ≤ 36864*e*y*log y := by
  rw [← mul_div_assoc] at hm
  have hh := (div_le_iff₀ (by positivity : 0 < 4608*y^2)).mp hm
  apply le_of_mul_le_mul_left _ hy
  linarith only [mul_le_mul_of_nonneg_right hk hx.le,mul_le_mul_of_nonneg_right hh hl]

lemma many_overlap (hy : 0 < y)
    (hm : (x/(4608*y^2))^2 ≤ 2*e*(x/y^4+1)) :
    x^2 ≤ 42467328*e*(y^4+x) := by
  rw [div_pow,div_le_iff₀ (by positivity)] at hm
  exact hm.trans_eq (by field_simp;ring)

lemma lower_choice (hy : 0 < y) (hl : 0 ≤ log y) (hx : 0 < x) (hk : y ≤ 4*k*log y)
    (hm : k*(x/(4608*y^2)) ≤ 2*e ∨ (x/(4608*y^2))^2 ≤ 2*e*(x/y^4+1)) :
    x ≤ 36864*e*y*log y ∨ x^2 ≤ 42467328*e*(y^4+x) :=
  hm.imp (many_failure hy hl hx hk) (many_overlap hy)

lemma cubic_range (hy : 2 ≤ y) (hl : 1/2 ≤ log y) (hx : 0 < x)
    (he : 0 ≤ e) (h : y^3 ≤ x*log y)
    (hm : x ≤ 36864*e*y*log y ∨ x^2 ≤ 42467328*e*(y^4+x)) :
    x ≤ 84934656*e*y*log y := by
  have hp : 1 ≤ y*log y := by nlinarith only [hy,hl]
  rcases hm with hs|hs
  · linarith only [hs,mul_nonneg he (show 0 ≤ y*log y by linarith)]
  have hv : y^4+x ≤ 2*x*(y*log y) := by
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ y by linarith),
      mul_le_mul_of_nonneg_left hp hx.le]
  apply le_of_mul_le_mul_right _ hx
  linarith only [hs,mul_le_mul_of_nonneg_left hv he]


end

end Steps.Returns
