import Steps.TwistPair

/-! A change of variables for which one simple zero carries all three factors. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical


lemma conic_lines {u v a b c M : ℕ} (hv : 0<v) (hm : 3*M ∣ v)
    (hc : a.Coprime b) (he : a^2+b^2=2*c^2)
    (hd : a^2=b^2+8*(u*v*(u-v))*(u+v)) (ht : v < u) :
    ∃ z w : ℕ, Lines z w (a^2) (b^2) (2*c^2) ∧ z.Coprime w ∧
       0 < w ∧ M ∣ w ∧ 3*w=8*(u*v*(u-v))*(u+v) := by
  have hu' : 0<u := hv.trans ht
  have hh : 3*M ∣ 8*(u*v*(u-v))*(u+v) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm _) _) _) _
  obtain ⟨t,ht'⟩ := hh
  let w := M*t
  have hw : 3*w=8*(u*v*(u-v))*(u+v) := by unfold w;rw [← mul_assoc,← ht']
  have hp : 0 < 8*(u*v*(u-v))*(u+v) := by
    have : 0 < u-v := by omega
    positivity
  refine ⟨b^2+2*w,w,⟨by omega,rfl,he.symm⟩,?_,by omega,dvd_mul_right _ _,hw⟩
  apply Nat.coprime_of_dvd
  intro p hp hz hv
  have h₁ : p ∣ a^2 := by
    rw [show a^2=b^2+2*w+w by omega]
    exact dvd_add hz hv
  have h₂ : p ∣ b^2 := (Nat.dvd_add_left (dvd_mul_of_dvd_right hv _)).mp hz
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow h₁) (hp.dvd_of_dvd_pow h₂))

end Steps.Spacing.Mark
