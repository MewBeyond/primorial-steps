import Steps.BoxCurveBounds

/-! Collinear triples cannot have both gaps large. No lower bound for the starting value is needed. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {a b m N x y z p q u v w i j k Z H : ℕ}

lemma forced_line (hx : 0 < x) (hy : y=x+p) (hz : z=y+q) (hz' : z ≤ 2*x)
    (hi : i < m) (hj : j < m) (hk : k < m)
    (he : a+i*b = u*x^2) (hf : a+j*b = v*y^2) (hg : a+k*b = w*z^2)
    (hp : p+q ≤ Z) (ha : a ≤ H)
    (ht : 24*H*Z^3 < x^4) (hs : 32*(m*b)*Z < x^2) :
    q*u+p*w = (p+q)*v ∧ bend a x y z p q ≤ inner b j x z p q := by
  have h₀ := weighted hy hz he hf hg
  have h₁ := bend_bound hx (by omega : y ≤ 2*x) hz' ha hp ht
  have h₂ := inner_bound hx hz' hj hp hs
  have h₃ := outer_bound hx (by omega : y ≤ 2*x) hz' hi hk hp hs
  have h₄ := denom_lower (by omega : x ≤ y) (by omega : y ≤ z)
  rw [add_assoc] at h₀
  have hq := unique_quotient h₀ (by omega) (by omega)
  rw [hq] at h₀
  exact ⟨hq,by omega⟩

lemma close_gaps (hx : 0 < x) (hy : y=x+p) (hz : z=y+q) (hp : 0 < p)
    (hj : j < m) (hk : k < m) (hg : a+k*b = w*z^2)
    (hw : m < w*N^3) (hl : bend a x y z p q ≤ inner b j x z p q) :
    p*q ≤ 2*b*N^3 := by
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
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
  calc
    _ ≤ w*N^3*(p*q) := Nat.mul_le_mul_right _ hw.le
    _ = w*(p*q)*N^3 := by ring
    _ ≤ 2*(m*b)*N^3 := Nat.mul_le_mul_right _ hh
    _ = _ := by ring


end

end Steps.Box
