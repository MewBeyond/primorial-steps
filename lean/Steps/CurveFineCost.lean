import Steps.CurveBandCost

/-! The volume test on either side of the change from six to eight columns. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
set_option exponentiation.threshold 10000

variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma Peak.volume (h : Peak m N b Q) (s : Broad m N B) (hl : P ≤ B) (hb : 0 < b) (hq : 0 < Q)
    (hv : V*(m*P^2) ≤ N^8*b) (hw : W*P^2 ≤ m*B^2) :
    Nat.factorial 8*span P Q N^13*V^3*W^2 < b^3*Q^28 := by
  have hm := s.start.trans_le s.length
  refine Nat.lt_of_mul_lt_mul_right (a:=m^3) ?_
  unfold span
  calc
    _ ≤ N*(P*Q*N^5)^13*V^3*W^2*m^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.factorial_le (by decide : 8 ≤ 10)).trans s.big))))
    _ = N^66*Q^13*P^3*(V*(m*P^2))^3*(W*P^2)^2 := by ring
    _ ≤ N^66*Q^13*B^3*(N^8*b)^3*(m*B^2)^2 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
        (Nat.pow_le_pow_left hv _)) (Nat.pow_le_pow_left hw _)
    _ = (N^90*B^7)*(Q^13*b^3*m^2) := by ring
    _ < m*Q^15*(Q^13*b^3*m^2) := Nat.mul_lt_mul_of_pos_right (h.fine s hq) (by positivity)
    _ = _ := by ring


lemma second_gain (s : Broad m N B) (hq : 0 < Q) (ha : b^5 ≤ m^6*Q^38) :
    N^67*b*(Q*m*B^2) < m^3*Q^9 := by
  have hm := s.positive
  have hn := s.start
  suffices hh : N^67*b*B^2 < m^2*Q^8 by
    calc
      _ = N^67*b*B^2*(m*Q) := by ring
      _ < m^2*Q^8*(m*Q) := Nat.mul_lt_mul_of_pos_right hh (by positivity)
      _ = _ := by ring
  apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=N^3665) ?_
  have hgain : 1 < N^3665 := one_lt_pow₀ s.base (by decide)
  calc
    _ = ((b^5)^1*(N^2000*B^5)^2*(1)^2)*1 := by ring
    _ ≤ ((m^6*Q^38)^1*(m^2)^2*(Q)^2)*1 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha 1)
      (Nat.pow_le_pow_left s.space 2))
      (Nat.pow_le_pow_left hq 2))
    _ < ((m^6*Q^38)^1*(m^2)^2*(Q)^2)*N^3665 := Nat.mul_lt_mul_of_pos_left
      hgain (by positivity)
    _ = _ := by ring

lemma label_cost (s : Broad m N B) (hb : 0 < b) (hq : 0 < Q) (hp : 0 < P)
    (hz : 0 < z) (hl : P ≤ B) (hr : Q^10 ≤ m) (hj : J*(m*P^2) ≤ N^14*z*b) :
    3*J*span P Q N^4 < b*z*Q^2 := by
  have hn : 3 ≤ N := le_trans (by decide) s.ten
  refine Nat.lt_of_mul_lt_mul_right (a:=m*P^2) ?_
  unfold span
  calc
    _ = 3*(J*(m*P^2))*(P*Q*N^5)^4 := by ring
    _ ≤ N*(N^14*z*b)*(P*Q*N^5)^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hj)
    _ = N^35*P^2*Q^2*(b*z*Q^2*P^2) := by ring
    _ ≤ N^35*B^2*Q^2*(b*z*Q^2*P^2) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)))
    _ < m*(b*z*Q^2*P^2) := Nat.mul_lt_mul_of_pos_right (band_room s hr) (by positivity)
    _ = _ := by ring

lemma six_cost (s : Broad m N B) (hb : 0 < b) (hq : 0 < Q) (hz : 0 < z)
    (hc : b^25 ≤ m^48) (ha : b^5 ≤ m^6*Q^38)
    (hv : V*(m*P^2) ≤ N^8*b ∨ V*(m*P^2) ≤ N^8*(Q*m*B^2))
    (hj : J*(m*P^2) ≤ N^14*z*b) :
    Nat.factorial 6*span P Q N^6*J^2*V < b*Q^15*z^2 := by
  have hf := (Nat.factorial_le (by decide : 6 ≤ 10)).trans s.big
  obtain ⟨R,hr,hg⟩ : ∃ R, V*(m*P^2) ≤ N^8*R ∧ N^67*b*R < m^3*Q^9 := by
    rcases hv with h₁|h₂
    · exact ⟨b,h₁,(by rw [mul_assoc,← pow_two];exact strong_gain s hq hc ha)⟩
    exact ⟨_,h₂,second_gain s hq ha⟩
  refine Nat.lt_of_mul_lt_mul_right (a:=m^3) ?_
  unfold span
  calc
    _ ≤ N*(P*Q*N^5)^6*J^2*V*m^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)))
    _ = N^31*Q^6*(J*(m*P^2))^2*(V*(m*P^2)) := by ring
    _ ≤ N^31*Q^6*(N^14*z*b)^2*(N^8*R) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)) hr
    _ = N^67*b*R*(Q^6*z^2*b) := by ring
    _ < m^3*Q^9*(Q^6*z^2*b) := Nat.mul_lt_mul_of_pos_right hg (by positivity)
    _ = _ := by ring

end

end Steps.Curve
