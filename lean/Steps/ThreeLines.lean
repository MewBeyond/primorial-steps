import Steps.LargeForms

/-! The linear change sending the three input marks to the other
    fixed points of the transpositions. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

def Lines (u v a b c : ℕ) : Prop := a=u+v ∧ b+2*v=u ∧ c=a+b

lemma Lines.budget {u v a b c : ℕ} (h : Lines u v a b c) (hu : 4*v ≤ u) :
    u^3 ≤ 2*(a*b*c) ∧ a*b*c ≤ 8*u^3 ∧
    27*v*u*(u-v) ≤ 27*u^2*v ∧ 27*v*u*(u-v) ≤ 27*u^3 ∧
    u^4 ≤ 2*a^3*(b+c) ∧ 2*a^3*(b+c) ≤ 48*u^4 ∧ 2*c^3*(3*v) ≤ 48*u^3*v := by
  obtain ⟨ha,hb,hc⟩ := h
  have hl : u^3 ≤ 2*(a*b*c) := by
    rw [pow_succ,sq]
    refine (Nat.mul_le_mul (Nat.mul_le_mul (by omega : u ≤ a) (by omega : u ≤ 2*b))
      (by omega : u ≤ c)).trans_eq ?_
    ring
  have hm : a*b*c ≤ 8*u^3 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (by omega : a ≤ 2*u) (by omega : b ≤ 2*u))
      (by omega : c ≤ 2*u)).trans_eq ?_
    ring
  have ht : 27*v*u*(u-v) ≤ 27*u^2*v :=
    (Nat.mul_le_mul_left _ (Nat.sub_le u v)).trans_eq (by ring)
  refine ⟨hl,hm,ht,ht.trans ((Nat.mul_le_mul_left _ (by omega : v ≤ u)).trans_eq
    (by ring)),?_,?_,?_⟩
  · rw [pow_succ]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega : u ≤ a) _).trans
      (Nat.le_mul_of_pos_left _ (by decide))) (by omega)
  · refine (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : a ≤ 2*u) 3))
      (by omega : b+c ≤ 3*u)).trans_eq ?_
    ring
  refine (Nat.mul_le_mul_right (3*v)
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : c ≤ 2*u) 3))).trans_eq ?_
  ring

lemma Lines.signed {u v a b c : ℕ} (h : Lines u v a b c) :
    (a:ℤ)+b+ -c=0 ∧ disc (a:ℤ) b (-(c:ℤ))= -((27*v*u*(u-v) : ℕ):ℤ) ∧
    tri (a:ℤ) b (-(c:ℤ))= -((a*b*c:ℕ):ℤ) ∧ (a:ℤ)-b=3*v ∧
    (b:ℤ)- -c=3*((u-v:ℕ):ℤ) ∧ -(c:ℤ)-a= -(3*(u:ℤ)) := by
  obtain ⟨ha,hb,hc⟩ := h
  have h₁ : (a:ℤ)-b=3*v := by omega
  have h₂ : (b:ℤ)- -c=3*((u-v:ℕ):ℤ) := by omega
  have h₃ : -(c:ℤ)-a= -(3*(u:ℤ)) := by omega
  refine ⟨by omega,?_,?_,h₁,h₂,h₃⟩
  · rw [disc,h₁,h₂,h₃]
    push_cast
    ring
  unfold tri
  push_cast
  ring

end Steps.Spacing.Mark
