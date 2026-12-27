import Steps.ThreeLines

/-! Reduction of the linear change of variables, including the primes
    two and three. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

lemma cap_unit {x y : ℕ} (hc : x.Coprime y) : Cap (x:ℤ) y 1 := by
  apply of_nat_cap
  rw [Int.natAbs_natCast,Int.natAbs_natCast,hc.gcd_eq_one]
  exact one_dvd _

lemma Lines.controls {u v a b c : ℕ} (h : Lines u v a b c) (hc : u.Coprime v) :
    Cap (b:ℤ) a 3 ∧ Cap (-(c:ℤ)) b 3 ∧ Cap (a:ℤ) (-(c:ℤ)) 3 ∧
    Cap ((u-v:ℕ):ℤ) a 2 ∧ Cap (u:ℤ) b 2 ∧ Cap (v:ℤ) (-(c:ℤ)) 2 := by
  obtain ⟨ha,hb,hc'⟩ := h
  have h₁ : Cap (b:ℤ) a 3 := by
    intro d hd he
    have hu : d ∣ 3*(u:ℤ) := by
      rw [show 3*(u:ℤ)=2*a+b by omega]
      exact dvd_add (dvd_mul_of_dvd_right he _) hd
    have hv : d ∣ 3*(v:ℤ) := by
      rw [show 3*(v:ℤ)=a-b by omega]
      exact dvd_sub he hd
    have hh := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hu) (Int.natAbs_dvd_natAbs.mpr hv)
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
      Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at hh
    exact Int.natAbs_dvd_natAbs.mp hh
  refine ⟨h₁,?_,?_,?_,?_,?_⟩
  · intro d hd he
    apply h₁ _ he
    rw [show (a:ℤ)=c-b by omega]
    exact dvd_sub (dvd_neg.mp hd) he
  · intro d hd he
    apply h₁ _ _ hd
    rw [show (b:ℤ)=c-a by omega]
    exact dvd_sub (dvd_neg.mp he) hd
  · have hg : (u-v).Coprime v := by
      apply Nat.coprime_add_self_left.mp
      rwa [Nat.sub_add_cancel (by omega : v ≤ u)]
    intro d hd he
    have hp : d ∣ 2*(v:ℤ) := by
      rw [show 2*(v:ℤ)=a-((u-v:ℕ):ℤ) by omega]
      exact dvd_sub he hd
    simpa only [mul_one] using ((cap_id _ 2).mul (cap_unit hg)) _ hd hp
  · intro d hd he
    have hp : d ∣ 2*(v:ℤ) := by
      rw [show 2*(v:ℤ)=u-b by omega]
      exact dvd_sub hd he
    simpa only [mul_one] using ((cap_id _ 2).mul (cap_unit hc)) _ hd hp
  intro d hd he
  have hp : d ∣ 2*(u:ℤ) := by
    rw [show 2*(u:ℤ)=c+v by omega]
    exact dvd_add (dvd_neg.mp he) hd
  simpa only [mul_one] using ((cap_id _ 2).mul (cap_unit hc.symm)) _ hd hp

end Steps.Spacing.Mark
