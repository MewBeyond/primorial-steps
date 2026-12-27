import Steps.BoxTightCost
import Steps.BoxPieces

/-! Retain the actual cofactor of the rightmost point in the two-end estimate. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma weighted_gaps {x y z p q w k : ℕ} (hx : 0 < x) (hy : y=x+p) (hz : z=y+q) (hp : 0 < p)
    (hj : j < m) (hk : k < m) (hg : a+k*b = w*z^2)
    (hl : bend a x y z p q ≤ inner b j x z p q) :
    w*(p*q) ≤ 2*(m*b) := by
  have hs : x^2 ≤ x*y+x*z+y*z := by
    have := Nat.mul_le_mul_left x (show x ≤ y by omega)
    rw [pow_two]
    omega
  have ha : a*p*q ≤ m*b*z^2 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (p+q)*x^2)
    refine le_trans ?_ (le_trans hl ?_)
    · rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ hs
    · unfold inner
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right b hj.le)))).trans_eq (by ring)
  have ht : k*b*(p*q) ≤ m*b*z^2 := Nat.mul_le_mul (Nat.mul_le_mul_right b hk.le)
    (by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))
  have hh : w*(p*q) ≤ 2*(m*b) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0 < z) : 0 < z^2)
    calc
      _ = (w*z^2)*(p*q) := by ring
      _ = a*p*q+k*b*(p*q) := by rw [← hg];ring
      _ ≤ m*b*z^2+m*b*z^2 := Nat.add_le_add ha ht
      _ = _ := by ring
  exact hh

lemma weighted_triple {X Z i j k p q : ℕ}
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hw : Inside S x X Z) (ht : Tight m N P a b Z)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hy : x j=x i+p) (hz : x k=x j+q) :
    t k*min p q^2 ≤ 2*(m*b) := by
  have hl := (g _ hi).2.1
  have hx : 0 < x i := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hl)
  have hu : Z < x i := Nat.lt_of_mul_lt_mul_right (ht.1.trans_lt hl)
  have hid := (hw _ hi).1
  have hkd := (hw _ hk).2
  have hp : p+q ≤ Z := by omega
  have hz' : x k ≤ 2*x i := by omega
  have hc : 24*top m a b*Z^3 < x i^4 := by
    have he := ht.2.1.trans_lt ((Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mpr hl)
    rw [mul_pow] at he
    exact Nat.lt_of_mul_lt_mul_right he
  have hs : 32*(m*b)*Z < x i^2 := by
    have he := ht.2.2.trans_lt ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hl)
    rw [mul_pow] at he
    exact Nat.lt_of_mul_lt_mul_right he
  obtain ⟨h₁,_,_,h₁'⟩ := h _ hi
  obtain ⟨h₂,_,_,h₂'⟩ := h _ hj
  obtain ⟨h₃,_,_,h₃'⟩ := h _ hk
  obtain ⟨_,hf⟩ := forced_line hx hy hz hz' h₁ h₂ h₃ h₁' h₂' h₃' hp
    (Nat.le_add_right a ((m-1)*b)) hc hs
  by_cases hp₀ : p=0
  · simp [hp₀]
  have hv := weighted_gaps hx hy hz (Nat.pos_of_ne_zero hp₀) h₂ h₃ h₃' hf
  rw [pow_two]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _))).trans hv

end

end Steps.Curve
