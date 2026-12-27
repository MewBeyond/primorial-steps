import Steps.CurveBand

/-! Margins for the tilted and translated determinants in the fifth-power envelope. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 5000000

lemma Band.combined (h : Band m N b Q) (s : Broad m N B) (hb : 0 < b) :
    N^13661*Q^1840*B^1028 < m^45*b^306 := by
  have hn := s.start
  have hm := s.positive
  apply (Nat.pow_lt_pow_iff_left (by decide : 95 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=N^174800*m^34884) ?_
  have hgain : N^1472595 < m^95 := s.save (by decide)
  calc
    _ = ((Q^38*m^6)^4600*(B^5)^19532*(m^6)^1214)*N^1472595 := by ring
    _ ≤ ((N^38*b^5)^4600*(m^2)^19532*(b^5)^1214)*N^1472595 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h.track 4600)
      (Nat.pow_le_pow_left s.fifth 19532))
      (Nat.pow_le_pow_left h.floor 1214))
    _ < ((N^38*b^5)^4600*(m^2)^19532*(b^5)^1214)*m^95 := Nat.mul_lt_mul_of_pos_left
      hgain (by positivity)
    _ = _ := by ring

lemma top_width (s : Broad m N B) (hQ : Q^25 ≤ m^3) :
    N^935*Q^118*B^32 < m^27 := by
  have hm := s.positive
  apply (Nat.pow_lt_pow_iff_left (by decide : 25 ≠ 0)).mp
  have hgain : N^23375 < m^1 := s.save (by decide)
  calc
    _ = ((Q^25)^118*(B^5)^160)*N^23375 := by ring
    _ ≤ ((m^3)^118*(m^2)^160)*N^23375 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_left hQ 118)
      (Nat.pow_le_pow_left s.fifth 160))
    _ < ((m^3)^118*(m^2)^160)*m^1 := Nat.mul_lt_mul_of_pos_left
      hgain (by positivity)
    _ = _ := by ring

lemma Peak.fine (h : Peak m N b Q) (s : Broad m N B) (hq : 0 < Q) :
    N^90*B^7 < m*Q^15 := by
  have hn := s.start
  have hm := s.positive
  apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=N^13550*m^9) ?_
  have hgain : 1 < N^13547 := one_lt_pow₀ s.base (by decide)
  calc
    _ = ((N^2000*B^5)^7*(m^3)^3)*1 := by ring
    _ ≤ ((m^2)^7*(N*Q^25)^3)*1 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_left s.space 7)
      (Nat.pow_le_pow_left h.lower 3))
    _ < ((m^2)^7*(N*Q^25)^3)*N^13547 := Nat.mul_lt_mul_of_pos_left
      hgain (by positivity)
    _ = _ := by ring

lemma strong_gain (s : Broad m N B) (hq : 0 < Q)
    (hc : b^25 ≤ m^48) (ha : b^5 ≤ m^6*Q^38) :
    N^67*b^2 < m^3*Q^9 := by
  have hm := s.positive
  apply (Nat.pow_lt_pow_iff_left (by decide : 950 ≠ 0)).mp
  have hgain : N^63650 < m^12 := s.save (by decide)
  calc
    _ = ((b^5)^225*(b^25)^31)*N^63650 := by ring
    _ ≤ ((m^6*Q^38)^225*(m^48)^31)*N^63650 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_left ha 225)
      (Nat.pow_le_pow_left hc 31))
    _ < ((m^6*Q^38)^225*(m^48)^31)*m^12 := Nat.mul_lt_mul_of_pos_left
      hgain (by positivity)
    _ = _ := by ring

lemma Peak.upright (h : Peak m N b Q) (s : Broad m N B) (hb : 0 < b) :
    Q*m*B^2 ≤ b := by
  have hn := s.start
  have hm := s.positive
  apply le_of_lt
  apply (Nat.pow_lt_pow_iff_left (by decide : 25 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=m^23*N^20000) ?_
  have hgain : 1 < N^20000 := one_lt_pow₀ s.base (by decide)
  calc
    _ = ((Q^25)^1*(N^2000*B^5)^10*(m^48)^1)*1 := by ring
    _ ≤ ((m^3)^1*(m^2)^10*(b^25)^1)*1 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h.upper 1)
      (Nat.pow_le_pow_left s.space 10))
      (Nat.pow_le_pow_left h.wide 1))
    _ < ((m^3)^1*(m^2)^10*(b^25)^1)*N^20000 := Nat.mul_lt_mul_of_pos_left
      hgain (by positivity)
    _ = _ := by ring

lemma Peak.gap (h : Peak m N b Q) (s : Broad m N B) (hq : 0 < Q) (hl : P ≤ B) :
    span P Q N^4 < b*Q^4 := by
  have hm := s.positive
  suffices H : (P*N^5)^4 < b by
    rw [show span P Q N = P*N^5*Q by unfold span;ring,mul_pow]
    exact Nat.mul_lt_mul_of_pos_right H (by positivity)
  apply (Nat.pow_lt_pow_iff_left (by decide : 25 ≠ 0)).mp
  calc
    _ = N^500*(P^5)^20 := by ring
    _ ≤ N^500*(m^2)^20 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left ((Nat.pow_le_pow_left hl _).trans s.fifth) _)
    _ < m^8*(m^2)^20 := Nat.mul_lt_mul_of_pos_right (s.save (by decide)) (by positivity)
    _ = m^48 := by ring
    _ ≤ _ := h.wide

end

end Steps.Curve
