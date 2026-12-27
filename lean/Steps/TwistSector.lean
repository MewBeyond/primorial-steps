import Steps.TwistLines

/-! Scale and ratio on the conic. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical


lemma conic_range {u v a b c z w B : ℕ} (hu : v<u)
    (h : Lines z w (a^2) (b^2) (2*c^2)) (hw : 3*w=8*(u*v*(u-v))*(u+v))
    (ha : a ≤ 2*u^2) (ha' : u^2 ≤ a) (hb : u^2 ≤ 2*b) (hc : u^2 ≤ c)
    (hl : 64*B*v ≤ u) :
    B*w ≤ z ∧ z ≤ 4*u^4 ∧ u^6 ≤ 2*(a*b*c) := by
  obtain ⟨h₁,h₂,_⟩ := h
  have hh : u^4 ≤ 4*z := by
    have hg := Nat.pow_le_pow_left hb 2
    rw [← pow_mul,mul_pow] at hg
    change u^4 ≤ 2^2*b^2 at hg
    omega
  have ht : w ≤ 16*u^3*v := by
    have hx : u-v ≤ u := Nat.sub_le _ _
    have hy : u+v ≤ 2*u := by omega
    refine (show w ≤ 3*w by omega).trans ?_
    rw [hw]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hx)) hy).trans_eq
      (by ring)
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    calc
      _ ≤ 4*(B*(16*u^3*v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
      _ = 64*B*v*u^3 := by ring
      _ ≤ u*u^3 := Nat.mul_le_mul_right _ hl
      _ = u^4 := by ring
      _ ≤ _ := hh
  · have hg := Nat.pow_le_pow_left ha 2
    rw [mul_pow,← pow_mul] at hg
    change a^2 ≤ 2^2*u^4 at hg
    omega
  rw [show u^6=u^2*u^2*u^2 by ring]
  exact (Nat.mul_le_mul (Nat.mul_le_mul ha' hb) hc).trans_eq (by ring)

end Steps.Spacing.Mark
