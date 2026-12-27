import Steps.CloseGcd
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div

/-! Three cyclic forms. The recurrence preserves their zero sum
    and moves their degrees by three at each step. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

variable {R : Type} [CommRing R]

def disc (a b c : R) := (a-b)*(b-c)*(c-a)
def tri (a b c : R) := a*b*c
def gain (n : ℕ) := 27*n^2-3

lemma gain_pos {n : ℕ} (hn : 0 < n) : 0 < gain n := by
  unfold gain
  have : 1 ≤ n^2 := Nat.pow_pos hn
  omega

lemma gain_cast {n : ℕ} (hn : 0 < n) :
    (gain n : R) = 27*(n:R)^2-3 := by
  have : 1 ≤ n^2 := Nat.pow_pos hn
  unfold gain
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl

noncomputable def cyc (a b c : R) : ℕ → R
  | 0 => a
  | 1 => 2*a^3*(b-c)
  | n+2 => -(2*(n+1:R)+1)*disc a b c*cyc a b c (n+1) +
      (gain (n+1) : R)*(tri a b c)^2*cyc a b c n

lemma disc_turn (a b c : R) : disc b c a=disc a b c := by unfold disc;ring
lemma tri_turn (a b c : R) : tri b c a=tri a b c := by unfold tri;ring

lemma cyc_sum {a b c : R} (h : a+b+c=0) (n : ℕ) :
    cyc a b c n+cyc b c a n+cyc c a b n=0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact h
  | one =>
    have hc : c= -(a+b) := by linear_combination h
    simp only [cyc,hc]
    ring
  | more n h₀ h₁ =>
    simp only [cyc]
    rw [disc_turn b c a,disc_turn a b c,
      tri_turn b c a,tri_turn a b c]
    linear_combination -(2*(n+1:R)+1)*disc a b c*h₁ +
      (gain (n+1) : R)*(tri a b c)^2*h₀

lemma cyc_map {S : Type} [CommRing S] (f : R →+* S) (a b c : R) (n : ℕ) :
    f (cyc a b c n)=cyc (f a) (f b) (f c) n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [cyc,map_ofNat]
  | more n h₀ h₁ =>
    simp only [cyc]
    simp only [disc,tri,map_mul,map_sub,map_add,map_pow,map_neg,map_ofNat,map_natCast,
      h₀,h₁,map_one]

end Steps.Spacing.Mark
