import Steps.OddGain

/-! The normalized product of the largest cube divisors is unbounded.
    We retain a height bound to make the gain quantitative. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma cubic_pell_pair {X Y u : ℕ} (h : X^2 = 1+3*Y^2) (hu : u^3 ∣ X) :
    (u*(X+2*Y))^3 ∣ 4*X*(X+2*Y)^3 ∧
    (X+Y)^3 ∣ 4*X*(X+2*Y)^3+1 ∧
    u^2 * (4*X*(X+2*Y)^3) ≤ 4*(u*(X+2*Y)*(X+Y))^2 := by
  refine ⟨by rw [mul_pow];exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right hu _) (dvd_refl _),?_,?_⟩
  · refine ⟨5*X+9*Y,?_⟩
    nlinarith only [congrArg (fun j : ℕ => j^2) h,congrArg (fun j : ℕ => j*Y^2) h]
  have hc : X*(X+2*Y) ≤ (X+Y)^2 := by nlinarith
  calc
    _ = 4*(u*(X+2*Y))^2*(X*(X+2*Y)) := by ring
    _ ≤ 4*(u*(X+2*Y))^2*(X+Y)^2 := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

theorem cubic_growth (B : ℕ) :
    ∃ u x a b : ℕ, B < u ∧ u ≤ x ∧ x ≤ 4*(3*u)^(4*u^2) ∧
      a^3 ∣ x ∧ b^3 ∣ x+1 ∧ u^2*x ≤ 4*(a*b)^2 := by
  obtain ⟨u,v,h,ho,hv,hu⟩ := large_odd B
  let X := (unitPower 3 u v (u^2)).1
  let Y := (unitPower 3 u v (u^2)).2
  have hd : u^3 ∣ X := odd_gain ho
  have hx : 1 ≤ X := (unitPower_size (D := 3) hu (u^2)).1
  have he : u ≤ X := Nat.le_of_dvd hx (dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) hd)
  have hl : v ≤ u := by nlinarith
  have hg : X+2*Y ≤ (3*u)^(u^2) :=
    (unitPower_height (by decide : 3 ≤ 2^2) (u := u) (v := v) (u^2)).trans
      (Nat.pow_le_pow_left (by omega) _)
  refine ⟨u,4*X*(X+2*Y)^3,u*(X+2*Y),X+Y,by omega,?_,?_,cubic_pell_pair (unitPower_norm h _) hd⟩
  · exact (he.trans (by omega : X ≤ 4*X)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have ht : X ≤ (3*u)^(u^2) := (Nat.le_add_right _ _).trans hg
  rw [mul_comm 4 (u^2),pow_mul]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 4 ht) (Nat.pow_le_pow_left hg 3)).trans
  exact le_of_eq (by ring)

theorem cubic_pair : LargePair 3 := by
  intro B _
  obtain ⟨u,x,a,b,hu,hx,_,ha,hb,hg⟩ := cubic_growth (4*B)
  refine ⟨x,a,b,by omega,ha,hb,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 4*B ≤ u^2 by nlinarith)).trans hg

end Steps.Spacing
