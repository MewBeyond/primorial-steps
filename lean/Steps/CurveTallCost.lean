import Steps.CurveTallScale

/-! Integer identities for the initial-interval margins at exponent 29/39. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N b Q P U V L a : ℕ}

set_option exponentiation.threshold 40000000

lemma Pin.first (h : Pin m N P Q b) (hb : 0 < b)
    (hp : m^2*P^2 ≤ N^5*b) (hv : V*(m*P^2) ≤ N^2*b) :
    N*span P Q N^1317*V^790 < b^542 := by
  have hn := h.high
  have hm := h.ample
  have hP := h.layer
  have hm' := (Nat.zero_lt_of_lt hn).trans_le h.length
  apply (Nat.pow_lt_pow_iff_left (by decide : 2900 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=N^4656878*P^763860*m^2292160*b^719780) ?_
  unfold span
  have hgain : N^23756278 < m^663 := gain_power hn hm (by decide)
  calc
    _ = ((V*(m*P^2))^2291000*(Q^580)^6585*(m^2*P^2)^580*(b^10)^71978)*N^23756278 := by ring
    _ ≤ ((N^2*b)^2291000*(m^31*P^116)^6585*(N^5*b)^580*(N*m^29)^71978)*N^23756278 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hv 2291000)
      (Nat.pow_le_pow_left h.quota 6585))
      (Nat.pow_le_pow_left hp 580))
      (Nat.pow_le_pow_left h.limit 71978))
    _ < ((N^2*b)^2291000*(m^31*P^116)^6585*(N^5*b)^580*(N*m^29)^71978)*m^663 := Nat.mul_lt_mul_of_pos_left
      hgain (by positivity)
    _ = _ := by ring

lemma Pin.second (h : Pin m N P Q b) (hb : 0 < b)
    (hv : V*(m*P^2) ≤ N^2*b) :
    N*span P Q N^13*V^5 < b^3*Q^28 := by
  have hn := h.high
  have hm := h.ample
  have hq := h.aux
  have hm' := (Nat.zero_lt_of_lt hn).trans_le h.length
  apply (Nat.pow_lt_pow_iff_left (by decide : 580 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=N^5931*m^3365*b^1160) ?_
  unfold span
  have hgain : N^44211 < m^1 := gain_power hn hm (by decide)
  calc
    _ = ((Q^7540)*((V*(m*P^2))^2900*(m^31*P^116)^15*(b^10)^116))*N^44211 := by ring
    _ ≤ ((Q^7540)*((N^2*b)^2900*(N*Q^580)^15*(N*m^29)^116))*N^44211 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left (Q^7540) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hv 2900)
      (Nat.pow_le_pow_left h.reach 15))
      (Nat.pow_le_pow_left h.limit 116)))
    _ < ((Q^7540)*((N^2*b)^2900*(N*Q^580)^15*(N*m^29)^116))*m^1 := Nat.mul_lt_mul_of_pos_left
      hgain (by positivity)
    _ = _ := by ring

end

end Steps.Curve
