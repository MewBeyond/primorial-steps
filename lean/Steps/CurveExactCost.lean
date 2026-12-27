import Steps.CurveAperture
import Steps.CurveBalanced

/-! Both volume tests close at power 117 by integer rearrangement. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 2000000

namespace Aperture

lemma coarse (s : Wide m N B) (h : Aperture m N P Q) (hp : 0 < P) (hb : 0 < b) (hX : 0 < X)
    (hv : V*m*P^2 ≤ N^4*b*X^2) (hw : W*P^2 ≤ m*B^2) :
    N*span P Q N^1455*V^599*W^274 < (b*X^2)^599 := by
  have hn := s.start
  have hm := s.positive
  have hB := s.pos
  unfold span
  apply (Nat.pow_lt_pow_iff_left (by decide : 117 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=N^518708*P^34047*m^70083*B^64116) ?_
  have hgain : 1 < N^238376 := one_lt_pow₀ s.base (by decide)
  calc
    _ = ((V*m*P^2)^70083*(W*P^2)^32058*(Q^1755)^97*(N^10000*B^468)^137)*1 := by ring
    _ ≤ ((N^4*b*X^2)^70083*(m*B^2)^32058*(m^94*P^351)^97*(m^211)^137)*1 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hv 70083)
      (Nat.pow_le_pow_left hw 32058))
      (Nat.pow_le_pow_left h.cap 97))
      (Nat.pow_le_pow_left s.space 137))
    _ < ((N^4*b*X^2)^70083*(m*B^2)^32058*(m^94*P^351)^97*(m^211)^137)*N^238376 := Nat.mul_lt_mul_of_pos_left
      hgain (by positivity)
    _ = _ := by ring

lemma fine (s : Wide m N B) (h : Aperture m N P Q) (hb : 0 < b) (hX : 0 < X)
    (hv : V*m*P^2 ≤ N^4*b*X^2) (hw : W*P^2 ≤ m*B^2) :
    N*span P Q N^13*V^3*W^2 < b^3*Q^28*(X^2)^3 := by
  have hn := s.start
  have hm := s.positive
  have hB := s.pos
  have hQ := hn.trans_le h.low
  unfold span
  apply (Nat.pow_lt_pow_iff_left (by decide : 117 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=N^2278*m^445*B^468) ?_
  have hgain : 1 < N^873 := one_lt_pow₀ s.base (by decide)
  calc
    _ = ((V*m*P^2)^351*(W*P^2)^234*(m^94*P^351)^1*(N^10000*B^468)^1)*1*(Q^1521) := by ring
    _ ≤ ((N^4*b*X^2)^351*(m*B^2)^234*(N*Q^1755)^1*(m^211)^1)*1*(Q^1521) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hv 351)
      (Nat.pow_le_pow_left hw 234))
      (Nat.pow_le_pow_left h.reach 1))
      (Nat.pow_le_pow_left s.space 1)))
    _ < ((N^4*b*X^2)^351*(m*B^2)^234*(N*Q^1755)^1*(m^211)^1)*N^873*(Q^1521) := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hgain (by positivity)) (by positivity)
    _ = _ := by ring

end Aperture

end

end Steps.Curve
