import Steps.LowGcd
import Mathlib.Tactic.LinearCombination

/-! Powering in two quadratic orders in a narrow positive sector.
    The parameter h is 0 or 1 and the generator satisfies z²+h z+1=0. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def Sector (h u v R : ℕ) : Prop :=
  h ≤ 1 ∧ 0 < v ∧ u.Coprime v ∧ h+2 ∣ v ∧ R+h*u*v=u^2+v^2

def Arc (h u v R n P Q : ℕ) : Prop :=
  (0 < Q ∨ n = 0) ∧ P.Coprime Q ∧ v ∣ Q ∧ ((P=1 ∧ Q=0) ∨ ∃ j : ℕ, v*P+R*j=u*Q) ∧
    P^2+Q^2=R^n+h*P*Q ∧ P ≤ u^n ∧ u^n ≤ 2^n*P

def Shift (h u v P Q S T : ℕ) : Prop :=
  S+v*Q=u*P ∧ T+h*v*Q=v*P+u*Q

lemma Sector.reflect {h u v R : ℕ} (hs : Sector h u v R) :
    u^2 ≤ 2*R ∧ R ≤ 2*u^2 ∨ u < v := by
  rcases lt_or_ge u v with hu|hu
  · exact Or.inr hu
  obtain ⟨hh,_,_,_,he⟩ := hs
  left
  rcases (show h=0 ∨ h=1 by omega) with rfl|rfl <;> constructor <;> nlinarith

lemma Sector.prime {h u v R p : ℕ} (hs : Sector h u v R) (hp : p.Prime) (hr : p ∣ R) :
    ¬p ∣ v ∧ ¬(2*u ≡ h*v [MOD p]) := by
  obtain ⟨hh,_,hc,hw,he⟩ := hs
  have hv : ¬p ∣ v := by
    intro ha
    have hu := Nat.dvd_add hr (dvd_mul_of_dvd_right ha (h*u))
    rw [he] at hu
    have hd := hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow ha (by decide : 2 ≠ 0))).mp hu)
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd ha)
  refine ⟨hv,fun hu => ?_⟩
  rcases (show h=0 ∨ h=1 by omega) with rfl|rfl
  · rw [zero_mul] at hu
    rcases hp.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp hu) with ha|ha
    · exact hv (ha.trans hw)
    rw [zero_mul,zero_mul,add_zero] at he
    rw [he] at hr
    exact hv (hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow ha (by decide : 2 ≠ 0))).mp hr))
  rw [one_mul] at hu he
  have hm : 4*R ≡ 3*v^2 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' (2*(2*u)*v)
    calc
      _ = (2*u)^2+4*v^2 := by nlinarith
      _ ≡ v^2+4*v^2 [MOD p] := (hu.pow 2).add_right _
      _ = 3*v^2+2*v*v := by ring
      _ ≡ 3*v^2+2*(2*u)*v [MOD p] := ((hu.symm.mul_left 2).mul_right v).add_left _
  have hx := (hm.dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_right hr _)
  rcases hp.dvd_mul.mp hx with ha|ha
  · exact hv (ha.trans hw)
  exact hv (hp.dvd_of_dvd_pow ha)

end Steps.Spacing
