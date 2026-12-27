import Steps.FourSeed

/-! A signed cubic duplication. Reordering the three absolute
    values avoids a condition on the real component. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma coprime_dup {x y : ℤ} (hc : x.natAbs.Coprime y.natAbs) (h3 : 3 ∣ x+y) :
    (x*(x+2*y)^3).natAbs.Coprime (-(y*(2*x+y)^3)).natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp h₁ h₂
  have hh := Nat.prime_iff_prime_int.mp hp
  have ha := Int.natAbs_dvd_natAbs.mp (by simpa using h₁ :
    (p:ℤ).natAbs ∣ (x*(x+2*y)^3).natAbs)
  have hb := Int.natAbs_dvd_natAbs.mp (by simpa using h₂ :
    (p:ℤ).natAbs ∣ (y*(2*x+y)^3).natAbs)
  have hd (hx : (p:ℤ) ∣ x) (hy : (p:ℤ) ∣ y) : False := by
    have hu := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hx) (Int.natAbs_dvd_natAbs.mpr hy)
    rw [Int.natAbs_natCast,hc.gcd_eq_one] at hu
    exact hp.not_dvd_one hu
  rcases hh.dvd_or_dvd ha with hx|hx
  · rcases hh.dvd_or_dvd hb with hy|hy
    · exact hd hx hy
    exact hd hx ((dvd_add_right (dvd_mul_of_dvd_right hx 2)).mp (hh.dvd_of_dvd_pow hy))
  have hu := hh.dvd_of_dvd_pow hx
  rcases hh.dvd_or_dvd hb with hy|hy
  · exact hd ((dvd_add_left (dvd_mul_of_dvd_right hy _)).mp hu) hy
  have hv := hh.dvd_of_dvd_pow hy
  have ht : (p:ℤ) ∣ 3*y := by
    rw [show 3*y=2*(x+2*y)-(2*x+y) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hu _) hv
  have hy' : (p:ℤ) ∣ y := by
    rcases hh.dvd_or_dvd ht with h|h
    · rw [show y=x+2*y-(x+y) by ring]
      exact dvd_sub hu (h.trans h3)
    exact h
  exact hd ((dvd_add_left (dvd_mul_of_dvd_right hy' _)).mp hu) hy'

lemma cube_identity (x y : ℤ) :
    x*(x+2*y)^3 + -(y*(2*x+y)^3) = (x+y)*(x-y)^3 := by ring

lemma odd_dup {x y : ℤ} (h : ¬2 ∣ x) : ¬2 ∣ x*(x+2*y)^3 := by
  have hp : _root_.Prime (2:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  intro he
  rcases hp.dvd_or_dvd he with hh|hh
  · exact h hh
  exact h ((dvd_add_left (dvd_mul_right _ _)).mp (hp.dvd_of_dvd_pow hh))

end Steps.Spacing
