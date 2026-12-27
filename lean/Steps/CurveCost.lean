import Steps.CurveMargins

/-! Coarse and fine size estimates from the two independent bounds on each scale. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X U V M Q N m P L : ℕ}

set_option exponentiation.threshold 60000

def span (P Q N : ℕ) := P*Q*N^5

lemma diameter (h : Range m N Q b) (hb : 0 < b)
    (hp : m^2*P^2 ≤ N^5*b) : span P Q N ^ 5 < b := by
  have hm : 0 < m := (Nat.zero_lt_of_lt h.positive).trans_le h.long
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=m^10) ?_
  unfold span
  calc
    _ = Q^10*N^50*(m^2*P^2)^5 := by ring
    _ ≤ m*N^50*(N^5*b)^5 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h.2.2.1)
      (Nat.pow_le_pow_left hp _)
    _ = m*b^2*(N^75*b^3) := by ring
    _ ≤ m*b^2*(N^75*(N*m^8)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.2.2.2.2)
    _ = m*b^2*(N^76*m^8) := by ring
    _ < m*b^2*(m*m^8) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right (h.save (by decide)) (by positivity)) (by positivity)
    _ = _ := by ring

lemma cost_coarse (h : Range m N Q b) (hb : 0 < b)
    (hp : m^2*P^2 ≤ N^5*b) (hv : V*(m*P^2) ≤ N^2*b) :
    N*span P Q N^273*V^135 < b^95 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=m^276) ?_
  unfold span
  calc
    _ = N^2732*Q^546*(V*(m*P^2))^270*(m^2*P^2)^3 := by ring
    _ ≤ N^2732*Q^546*(N^2*b)^270*(N^5*b)^3 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)) (Nat.pow_le_pow_left hp _)
    _ = (N^3287*Q^546*b^83)*b^190 := by ring
    _ < m^276*b^190 := Nat.mul_lt_mul_of_pos_right h.coarse (by positivity)
    _ = _ := by ring

lemma cost_first (h : Range m N Q b) (hb : 0 < b)
    (hp : m^2*P^2 ≤ N^5*b) (hv : V*(m*P^2) ≤ N^2*b) :
    Nat.factorial 253*span P Q N^3003*V^1485 < b^1045 := by
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_eq
    ((Nat.pow_lt_pow_iff_left (by decide : 11 ≠ 0)).mpr (cost_coarse h hb hp hv)) (by ring))
  have hf := h.1.trans (Nat.le_self_pow (by decide : 11 ≠ 0) _)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)).trans_eq (by ring)

lemma cost_fine (h : Range m N Q b) (hb : 0 < b)
    (hp : m^2*P^2 ≤ N^5*b) (hv : V*(m*P^2) ≤ N^2*b) :
    Nat.factorial 10*span P Q N^21*V^6 < b^4*Q^45 := by
  have hq : 0 < Q := (Nat.zero_lt_of_lt h.positive).trans_le h.ordered
  have hn := (Nat.factorial_le (by decide : 10 ≤ 253)).trans h.1
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=m^30) ?_
  unfold span
  calc
    _ = (Nat.factorial 10)^2*N^210*Q^42*(V*(m*P^2))^12*(m^2*P^2)^9 := by ring
    _ ≤ N^2*N^210*Q^42*(N^2*b)^12*(N^5*b)^9 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _))) (Nat.pow_le_pow_left hv _))
      (Nat.pow_le_pow_left hp _)
    _ = (N^281*b^13)*(Q^42*b^8) := by ring
    _ < m^30*Q^48*(Q^42*b^8) := Nat.mul_lt_mul_of_pos_right h.fine (by positivity)
    _ = _ := by ring


end

end Steps.Curve
