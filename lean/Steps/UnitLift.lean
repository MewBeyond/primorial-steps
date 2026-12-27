import Steps.UnitPowers

/-! One further digit of precision in the second coordinate. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma mod_scale {p n a b z : ℕ} (hd : p ∣ z) (he : a ≡ b [MOD n]) :
    z*a ≡ z*b [MOD p*n] := (he.mul_left' z).of_dvd (Nat.mul_dvd_mul hd (dvd_refl _))

lemma unit_tangent {D p M u v : ℕ} (hp : p ∣ M)
    (hu : u ≡ 1 [MOD p*M]) (hv : M ∣ v) (j : ℕ) :
    (unitPower D u v j).1 ≡ 1 [MOD p*M] ∧
    (unitPower D u v j).2 ≡ j*v [MOD p*(p*M)] := by
  induction j with
  | zero => simp [unitPower,Nat.ModEq.refl]
  | succ j ih =>
    let X := (unitPower D u v j).1
    let Y := (unitPower D u v j).2
    have hy : M ∣ Y := ((ih.2.of_mul_left p |>.of_mul_left p).dvd_iff (dvd_refl _)).mpr
      (dvd_mul_of_dvd_right hv _)
    have hh : D*v*Y ≡ 0 [MOD p*M] := Nat.modEq_zero_iff_dvd.mpr
      (Nat.mul_dvd_mul (dvd_mul_of_dvd_right (hp.trans hv) _) hy)
    have hx : v*X ≡ v [MOD p*(p*M)] := by
      simpa only [mul_one] using mod_scale (hp.trans hv) ih.1
    have hz : u*Y ≡ j*v [MOD p*(p*M)] := by
      rw [mul_comm u Y]
      have hw := mod_scale (hp.trans hy) hu
      rw [mul_one] at hw
      exact hw.trans ih.2
    rw [unitPower]
    refine ⟨?_,?_⟩
    · simpa only [one_mul,add_zero] using (hu.mul ih.1).add hh
    rw [add_mul,one_mul,add_comm (j*v)]
    exact hx.add hz

lemma norm_first_digit {D p M X Y n : ℕ}
    (hM : M = p^n) (hc : Nat.Coprime p 2)
    (h : X^2 = 1+D*Y^2) (hx : X ≡ 1 [MOD p]) (hy : p*M ∣ Y) :
    X ≡ 1 [MOD p*(p*M)] := by
  have hx' : 1 ≤ X := by nlinarith
  have hg : Nat.Coprime (p*(p*M)) (X+1) := by
    rw [hM,← pow_succ',← pow_succ']
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.symm (show Nat.gcd (X+1) p = 1 from
      (hx.add_right 1).gcd_eq.trans hc.symm)
  have he : p*(p*M) ∣ (X+1)*(X-1) := by
    have hu : (X+1)*(X-1) = D*Y^2 := by
      nlinarith only [h,Nat.sub_add_cancel hx',congrArg (fun z : ℕ => X*z)
        (Nat.sub_add_cancel hx')]
    rw [hu,sq]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul ((dvd_mul_right p M).trans hy) hy) _
  exact ((Nat.modEq_iff_dvd' hx').mpr (hg.dvd_of_dvd_mul_left he)).symm

end Steps.Spacing
