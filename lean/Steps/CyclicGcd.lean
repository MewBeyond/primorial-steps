import Steps.Radius

/-! A two-column determinant bounds the loss in primitive reduction. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

noncomputable def factorD : ℕ → ℤ
  | 0 => -2
  | n+1 => -(gain (n+1):ℤ)*factorD n

lemma factorD_ne (n : ℕ) : factorD n ≠ 0 := by
  induction n with
  | zero => rw [factorD];decide
  | succ n ih =>
    rw [factorD]
    exact mul_ne_zero (neg_ne_zero.mpr (by have := gain_pos (by omega : 0 < n+1);positivity)) ih

theorem determinant {a b c : ℤ} (he : a+b+c=0) (n : ℕ) :
    cyc a b c (n+1)*cyc b c a n-cyc b c a (n+1)*cyc a b c n =
      factorD n*(tri a b c)^(2*n+1)*quad a b := by
  induction n with
  | zero =>
    rw [show c= -(a+b) by omega]
    simp only [cyc,factorD,tri,quad]
    ring
  | succ n ih =>
    simp only [cyc]
    rw [disc_turn a b c,tri_turn a b c,factorD,
      show 2*(n+1)+1=2*n+1+2 by omega,pow_add]
    linear_combination -(gain (n+1):ℤ)*(tri a b c)^2*ih

noncomputable def allowance (n : ℕ) :=
  (factorD n*(margin n*margin n*margin n)^(2*n+1)*factorQ n).natAbs

lemma allowance_pos (n : ℕ) : 0 < allowance n := by
  have hm := margin_pos n
  have hf := factorQ_pos n
  unfold allowance
  apply Int.natAbs_pos.mpr
  exact mul_ne_zero (mul_ne_zero (factorD_ne n) (by positivity)) hf.ne'

theorem cyclic_gcd {a b c g : ℤ} {n : ℕ} (he : a+b+c=0)
    (h₁ : Cap b a 3) (h₂ : Cap c b 3) (h₃ : Cap a c 3)
    (ha : g ∣ cyc a b c n) (hb : g ∣ cyc b c a n) (hc : g ∣ cyc c a b n) :
    g.natAbs ∣ allowance n := by
  have hv := cap_all he h₁ h₂ h₃ ha hb hc
  have hw := (cap_radius he h₁ h₂ h₃ n).swap.of_left ha
  have hd := dvd_sub (dvd_mul_of_dvd_right hb (cyc a b c (n+1)))
    (dvd_mul_of_dvd_right ha (cyc b c a (n+1)))
  rw [determinant he] at hd
  exact Int.natAbs_dvd_natAbs.mpr (((cap_id _ _).mul (hv.pow (2*n+1)) |>.mul hw)
    _ (dvd_refl _) hd)

end Steps.Spacing.Mark
