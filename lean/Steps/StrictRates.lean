import Steps.HarmonicMod

/-! An isolated prime in the upper half of the denominator range prevents a tie. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


lemma cross_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p^2 ≤ q)
    (he : rate (p^2) = rate q) :
    p*q*num q (p^2) + num q p + q*num q q + p*den q =
      p*q*num q q + den q + p*num q (p^2) + q*num q p := by
  have hp' := hp.two_le
  have h₁ : p ≤ q := le_trans (by nlinarith : p ≤ p^2) h
  rw [square_formula hp,prime_formula hq,avg] at he
  have hu := sub_pos.mpr (two_cast hp.two_le)
  have hv := sub_pos.mpr (two_cast hq.two_le)
  field_simp at he
  have he' := congrArg (fun x : ℝ => x*den q) he
  have hreal :
      (p:ℝ)*q*num q (p^2) + num q p + (q:ℝ)*num q q + (p:ℝ)*den q =
      (p:ℝ)*q*num q q + den q + (p:ℝ)*num q (p^2) + (q:ℝ)*num q p := by
    rw [num_real h,num_real h₁,num_real (le_refl q)]
    linarith only [he']
  exact_mod_cast hreal

theorem no_tie {p q l : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : l.Prime)
    (hp' : 2 < p) (hpl : p < l) (hlb : l ≤ p^2) (hbq : p^2 ≤ q) (hh : q < 2*l) :
    rate (p^2) ≠ rate q := by
  intro he
  have hlq := hlb.trans hbq
  have hn := num_low hl.pos hlq hpl
  have hs := num_high hl.pos hlq hlb
  have ht := num_high hl.pos hlq hlq
  have hd := den_dvd hl.pos hlq
  have hleft := ((((hs.mul_left (p*q)).add hn).add (ht.mul_left q)).add (hd.mul_left p))
  have hright := ((((ht.mul_left (p*q)).add hd).add (hs.mul_left p)).add (hn.mul_left q))
  rw [cross_sum hp hq hbq he] at hleft
  have hx := hright.symm.trans hleft
  simp only [mul_zero,add_zero] at hx
  have hmod : p ≡ q [MOD l] := Nat.ModEq.cancel_right_of_coprime
    (cof_unit hl hh).gcd_eq_one (Nat.ModEq.add_left_cancel' (p*q*cof q (l-1)) hx)
  have hu := (Nat.modEq_iff_dvd' (by omega : p ≤ q)).mp hmod
  have heq := Nat.eq_of_dvd_of_lt_two_mul (by omega : q-p ≠ 0) hu (by omega)
  have h₁ := hp.eq_two_or_odd
  have h₂ := hq.eq_two_or_odd
  have h₃ := hl.eq_two_or_odd
  omega

end Steps.Slope
