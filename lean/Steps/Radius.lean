import Steps.SmallDivisors

/-! Bound the extra quadratic factor of the determinant by descent
    along the differential identity. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

def quad (a b : ℤ) := a^2+a*b+b^2

lemma quad_turn {a b c : ℤ} (he : a+b+c=0) : quad b c=quad a b := by
  rw [show c= -(a+b) by omega]
  unfold quad
  ring

lemma cap_quad {a b : ℤ} (h : Cap b a 3) : Cap (quad a b) a 9 := by
  intro d hd ha
  apply (h.swap.pow 2) d ha
  exact (dvd_add_right (dvd_add (dvd_pow ha (by decide : 2 ≠ 0))
    (dvd_mul_of_dvd_left ha _))).mp hd

noncomputable def factorQ : ℕ → ℤ
  | 0 => 9
  | n+1 => (gain (n+1):ℤ)*9*(9*9*9)*factorQ n

lemma factorQ_pos (n : ℕ) : 0 < factorQ n := by
  induction n with
  | zero => rw [factorQ];norm_num
  | succ n ih => rw [factorQ];have := gain_pos (by omega : 0 < n+1);positivity

lemma cap_radius {a b c : ℤ} (he : a+b+c=0)
    (h₁ : Cap b a 3) (h₂ : Cap c b 3) (h₃ : Cap a c 3) (n : ℕ) :
    Cap (quad a b) (cyc a b c n) (factorQ n) := by
  induction n with
  | zero => exact cap_quad h₁
  | succ n ih =>
    have hu := cap_quad h₁
    have hv := cap_quad h₂
    have hw := cap_quad h₃
    rw [quad_turn he] at hv
    rw [quad_turn (a := b) (by omega : b+c+a=0),quad_turn he] at hw
    obtain ⟨w,hh⟩ := evaluated_flow he n
    intro d hd hg
    rw [factorQ]
    apply (((cap_id _ _).mul hv).mul ((hu.mul hv).mul hw)).mul ih d hd
    apply (dvd_sub_right (dvd_mul_of_dvd_right hg ((3*(n+1:ℤ)+1)*(2*a+b)))).mp
    unfold tri at hh
    rw [← hh]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _

end Steps.Spacing.Mark
