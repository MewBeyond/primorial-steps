import Steps.CurveBandPrice
import Steps.CurveSteepGrid

/-! A coarse determinant with 22,763 columns works throughout the amplified range. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 50000

def breadth (m N P B b Q : ℕ) := fluctuationWidth m N B P b (Q*N^3)

lemma breadth_bound (hn : 10 ≤ N) {R : ℕ} (hb : b ≤ R) (hq : Q*m*B^2 ≤ R) :
    breadth m N P B b Q*(m*P^2) ≤ N^8*R := by
  have hn' : 0 < N := by omega
  unfold breadth fluctuationWidth
  refine (Nat.div_mul_le_self _ _).trans ?_
  calc
    _ = N^2*b+2*N^7*(Q*m*B^2) := by ring
    _ ≤ N^7*R+2*N^7*R := Nat.add_le_add
      (Nat.mul_le_mul (Nat.pow_le_pow_right hn' (by decide)) hb) (Nat.mul_le_mul_left _ hq)
    _ = 3*(N^7*R) := by ring
    _ ≤ N*(N^7*R) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

lemma cost_skew (h : Band m N b Q) (s : Broad m N B) (hb : 0 < b)
    (hz : 0 < z) (hj : J*(m*P^2) ≤ N^14*z*b)
    (hv : V*(m*P^2) ≤ N^8*(Q*m*B^2)) (hw : W*P^2 ≤ m*B^2) :
    N*span P Q N^1534*J^253*V^306*W^208 < b^559*z^253 := by
  have hm := s.positive
  refine Nat.lt_of_mul_lt_mul_right (a:=m^559) ?_
  unfold span
  calc
    _ = N^7671*Q^1534*(J*(m*P^2))^253*(V*(m*P^2))^306*(W*P^2)^208 := by ring
    _ ≤ N^7671*Q^1534*(N^14*z*b)^253*(N^8*(Q*m*B^2))^306*(m*B^2)^208 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _))
        (Nat.pow_le_pow_left hv _)) (Nat.pow_le_pow_left hw _)
    _ = N^13661*Q^1840*B^1028*(z^253*b^253*m^514) := by ring
    _ < (m^45*b^306)*(z^253*b^253*m^514) := Nat.mul_lt_mul_of_pos_right
      (h.combined s hb) (by positivity)
    _ = _ := by ring

lemma cost_upright (s : Broad m N B) (hQ : Q^25 ≤ m^3) (hb : 0 < b)
    (hv : V*(m*P^2) ≤ N^8*b) (hw : W*P^2 ≤ m*B^2) :
    N*span P Q N^118*V^43*W^16 < b^43 := by
  have hm := s.positive
  refine Nat.lt_of_mul_lt_mul_right (a:=m^43) ?_
  unfold span
  calc
    _ = N^591*Q^118*(V*(m*P^2))^43*(W*P^2)^16 := by ring
    _ ≤ N^591*Q^118*(N^8*b)^43*(m*B^2)^16 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)) (Nat.pow_le_pow_left hw _)
    _ = N^935*Q^118*B^32*(b^43*m^16) := by ring
    _ < m^27*(b^43*m^16) := Nat.mul_lt_mul_of_pos_right (top_width s hQ) (by positivity)
    _ = _ := by ring

lemma breadth_cases (s : Broad m N B) :
    breadth m N P B b Q*(m*P^2) ≤ N^8*b ∨
    breadth m N P B b Q*(m*P^2) ≤ N^8*(Q*m*B^2) := by
  rcases le_total b (Q*m*B^2) with h|h
  · exact Or.inr (breadth_bound s.ten h le_rfl)
  exact Or.inl (breadth_bound s.ten le_rfl h)

end

end Steps.Curve
