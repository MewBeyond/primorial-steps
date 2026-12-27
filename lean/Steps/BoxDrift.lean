import Steps.BoxDerivative
import Steps.BoxScaleCost

/-! The residual and its contribution to the product of column sizes. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b U V W X Z K z i j : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

def thickness (m N P b z : ℕ) := N^8*z*b/(m*P^2)

lemma drift_band (h : Points m N a b S t x) (g : Tier m N P S t x)
    (s : Scale m N B) (hh : Height m N B a b)
    (hp : 0 < P) (hb : B^2 ≤ b) (hw : Inside S x X (P*N^2))
    (hi : i ∈ S) (hj : j ∈ S) :
    (drift (x j) (t j) (x i) (t i)).natAbs ≤ thickness m N P b (x j) := by
  have hm := s.start.trans_le s.length
  have hx : m^2*P^2 ≤ x i^2*N^2 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left (g _ hi).2.1.le 2
  have hgap : ((x i:ℤ)-x j).natAbs ≤ P*N^2 := by
    have := hw _ hi
    have := hw _ hj
    omega
  have he := (drift_norm (h _ hi).2.2.2 (h _ hj).2.2.2 (h _ hi).1 (h _ hj).1
    hgap (g _ hi).2.2 (g _ hj).2.2).trans
    (drift_remainder s hb (g.bounds h s hh hj).1 (g _ hj).2.1)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < m*P^2)).mpr
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = (drift (x j) (t j) (x i) (t i)).natAbs*(m^2*P^2) := by ring
    _ ≤ (drift (x j) (t j) (x i) (t i)).natAbs*(x i^2*N^2) := Nat.mul_le_mul_left _ hx
    _ = (drift (x j) (t j) (x i) (t i)).natAbs*x i^2*N^2 := by ring
    _ ≤ N^6*x j*b*m*N^2 := Nat.mul_le_mul_right _ he
    _ = _ := by ring

lemma drift_margin (s : Scale m N B) (hl : P ≤ B) (hd : b ≤ N^23*P^2*B^4) :
    N^54*P^4*b*B^2 < m^3 := by
  have hn := s.start
  calc
    _ ≤ N^54*P^4*(N^23*P^2*B^4)*B^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ = N^77*P^6*B^6 := by ring
    _ ≤ N^78*B^6*B^6 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_right hn (by decide)) (Nat.pow_le_pow_left hl _))
    _ = (N^26*B^4)^3 := by ring
    _ < _ := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mpr (s.limit (by decide) le_rfl)

lemma drift_cost (s : Scale m N B) (hl : P ≤ B) (hd : b ≤ N^23*P^2*B^4)
    (hb : 0 < b) (hu : b ≤ m*B^2) (hz : 0 < z) :
    Nat.factorial 8*(P*N^2)^12*(thickness m N P b z)^3*(spread m N B P b) < b^2*z^3 := by
  let V := spread m N B P b
  let W := thickness m N P b z
  have hv : V*P^2 ≤ N^5*B^2 := spread_mid s hu
  have hw : W*(m*P^2) ≤ N^8*z*b := Nat.div_mul_le_self _ _
  have hf := (Nat.factorial_le (by decide : 8 ≤ 10)).trans s.big
  refine Nat.lt_of_mul_lt_mul_right (a:=m^3) ?_
  calc
    _ ≤ N*(P*N^2)^12*W^3*V*m^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)))
    _ = N^25*P^4*(W*(m*P^2))^3*(V*P^2) := by ring
    _ ≤ N^25*P^4*(N^8*z*b)^3*(N^5*B^2) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)) hv
    _ = (N^54*P^4*b*B^2)*(b^2*z^3) := by ring
    _ < m^3*(b^2*z^3) := Nat.mul_lt_mul_of_pos_right (drift_margin s hl hd) (by positivity)
    _ = _ := by ring


end

end Steps.Box
