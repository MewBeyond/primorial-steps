import Steps.CurveWeighted

/-! A cubic gap after paying for the size of the slope on a collinear window. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma slope_difference {x z u w k : ℕ}
    (he : a+i*b = u*x^2) (hf : a+k*b = w*z^2)
    (hi : i < m) (hk : k < m) (hz : z=x+d) (hl : z ≤ m*P) :
    ((w:ℤ)-u).natAbs*x^2 ≤ 2*w*d*(m*P)+m*b := by
  have ht : w*z^2 = w*x^2+w*d*(z+x) := by rw [hz];ring
  have hv : w*d*(z+x) ≤ 2*w*d*(m*P) := by
    refine (Nat.mul_le_mul_left (w*d) (by omega : z+x ≤ 2*(m*P))).trans_eq ?_
    ring
  have h₁ := Nat.mul_le_mul_right b hi.le
  have h₂ := Nat.mul_le_mul_right b hk.le
  rw [← Int.natAbs_natCast (x^2),← Int.natAbs_mul,sub_mul,
    ← Int.natCast_mul,← Int.natCast_mul]
  omega

lemma slope_margin {x w c r : ℕ} (hn : 10 ≤ N) (hm : 0 < m) (hp : 0 < P)
    (hb : 0 < b) (hd : 0 < d) (h₁ : d ≤ m*P) (h₂ : d ≤ P*N^10)
    (h₃ : m*P ≤ x*N) (h₄ : r ≤ d) (hw : w*r^2 ≤ 2*(m*b))
    (hc : c*x^2 ≤ 2*w*d*(m*P)+m*b) :
    c*r^3 < N^24*(d*b) := by
  have hn' : 0 < N := by omega
  have h₅ : r ≤ P*N^10 := h₄.trans h₂
  have ht : r^3 ≤ d*(m*P)*(P*N^10) := by
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul h₄ (h₄.trans h₁)) h₅
  have hu : 5*N^12 < N^24 := by
    have h : 5 < N^12 := lt_of_lt_of_le (by omega : 5 < N) (Nat.le_self_pow (by decide) N)
    exact (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hn')).trans_eq (by ring)
  refine Nat.lt_of_mul_lt_mul_right (a:=(m*P)^2) ?_
  calc
    _ ≤ c*r^3*(x*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ _)
    _ = c*x^2*r^3*N^2 := by ring
    _ ≤ (2*w*d*(m*P)+m*b)*r^3*N^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = (2*d*(m*P)*(w*r^2)*r+m*b*r^3)*N^2 := by ring
    _ ≤ (2*d*(m*P)*(2*(m*b))*(P*N^10)+m*b*(d*(m*P)*(P*N^10)))*N^2 :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) h₅)
        (Nat.mul_le_mul_left _ ht))
    _ = 5*N^12*(d*b)*(m*P)^2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hu (by positivity))
      (by positivity)

lemma slope_space {c r v K : ℕ} (h : c*r^3 < N^24*(d*b))
    (hk : d*b ≤ K*c) (hv : v*N^8 ≤ r) : v^3 < K := by
  refine Nat.lt_of_mul_lt_mul_right (a:=N^24*c) ?_
  calc
    _ = c*(v*N^8)^3 := by ring
    _ ≤ c*r^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
    _ < N^24*(d*b) := h
    _ ≤ N^24*(K*c) := Nat.mul_le_mul_left _ hk
    _ = _ := by ring

end

end Steps.Curve
