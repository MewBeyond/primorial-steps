import Steps.CurveBandCost

/-! Transfer the two scaled tests to the exact frame exponents. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 3000000

lemma angled_center (hn : angled.size.factorial ≤ N)
    (h : N*U^118*V^43*W^16 < b^43) :
    angled.size.factorial*U^angled.totalU*V^angled.saved*W^(angled.totalV-angled.saved) <
      b^angled.saved := by
  obtain ⟨h₁,h₂,h₃,_⟩ := angled_shape
  rw [h₁,h₂,h₃,show 59*22763-43*22763 = (16:ℕ)*22763 by decide]
  exact scaled_volume (by decide : 0 < 22763) hn h

lemma angled_skew (hn : angled.size.factorial ≤ N)
    (h : N*U^1534*J^253*V^306*W^208 < b^559*z^253) :
    angled.size.factorial*U^angled.totalU*J^angled.sloped*V^(angled.saved-angled.sloped)*
      W^(angled.totalV-angled.saved) < b^angled.saved*z^angled.sloped := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := angled_shape
  have ht := Nat.pow_lt_pow_left h (by decide : 1751 ≠ 0)
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hn.trans (Nat.le_self_pow
      (by decide : 1751 ≠ 0) N)))))) ?_
  rw [h₁,h₂,h₃,h₄,show 43*22763-253*1751 = (306:ℕ)*1751 by decide,
    show 59*22763-43*22763 = (208:ℕ)*1751 by decide]
  rw [mul_pow,mul_pow,mul_pow,mul_pow,mul_pow,← pow_mul U,← pow_mul J,
    ← pow_mul V,← pow_mul W,← pow_mul b,← pow_mul z] at ht
  exact ht

lemma angle_choice (s : Broad m N B) (he : Equipment L angled N)
    (h : Band m N b Q) (hb : 0 < b) (hz : 0 < z)
    (hj : J*(m*P^2) ≤ N^14*z*b) (hw : W*P^2 ≤ m*B^2) :
    Choice angled (span P Q N) (breadth m N P B b Q) W J b z := by
  rcases breadth_cases (P:=P) (Q:=Q) (b:=b) s with hv|hv
  · have hq : Q^25 ≤ m^3 := by
      calc
        _ ≤ Q^(10*3) := Nat.pow_le_pow_right (s.start.trans_le h.lower) (by decide)
        _ = (Q^10)^3 := by rw [pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left (h.roof s) _
    exact Or.inl (angled_center he.factor (cost_upright s hq hb hv hw))
  exact Or.inr (angled_skew he.factor (cost_skew h s hb hz hj hv hw))

end

end Steps.Curve
