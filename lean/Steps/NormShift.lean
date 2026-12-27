import Steps.Sector

/-! The norm and primitivity are preserved by each multiplication. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma Shift.norm {h u v R n P Q S T : ℕ} (hs : Sector h u v R)
    (h₀ : Arc h u v R n P Q) (h₁ : Shift h u v P Q S T) :
    S^2+T^2=R^(n+1)+h*S*T := by
  obtain ⟨_,_,_,_,he⟩ := hs
  obtain ⟨_,_,_,_,hf,_,_⟩ := h₀
  obtain ⟨ha,hb⟩ := h₁
  rw [pow_succ]
  zify at *
  have hu : (S:ℤ)=u*P-v*Q := by linarith
  have hv : (T:ℤ)=v*P+(u-h*v)*Q := by linarith
  rw [hu,hv]
  linear_combination (u^2-h*u*v+v^2)*hf - (R:ℤ)^n * he

lemma Shift.cross {h u v R P Q S T : ℕ} (hs : Sector h u v R)
    (h₁ : Shift h u v P Q S T) : v*S+R*Q=u*T := by
  obtain ⟨_,_,_,_,he⟩ := hs
  obtain ⟨ha,hb⟩ := h₁
  nlinarith only [congrArg (fun z => z*Q) he,congrArg (fun z => v*z) ha,congrArg (fun z => u*z) hb]

lemma Shift.coprime {h u v R n P Q S T : ℕ} (hs : Sector h u v R)
    (h₀ : Arc h u v R n P Q) (h₁ : Shift h u v P Q S T) :
    S.Coprime T := by
  have he := h₁.norm hs h₀
  obtain ⟨_,hc,_,ht,_⟩ := h₀
  rcases ht with ⟨rfl,rfl⟩|⟨j,hj⟩
  · have h := hs.2.2.1
    simp only [Shift,mul_zero,add_zero,mul_one] at h₁
    rwa [h₁.1,h₁.2]
  apply Nat.coprime_of_dvd
  intro p hp hS hT
  have hr : p ∣ R := by
    have hu := Nat.dvd_add (dvd_pow hS (by decide : 2 ≠ 0)) (dvd_pow hT (by decide : 2 ≠ 0))
    rw [he] at hu
    exact hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_of_dvd_right hT _)).mp hu)
  obtain ⟨hv,hd⟩ := hs.prime hp hr
  have ht : T + R*j + h*v*Q=2*u*Q := by nlinarith only [hj,h₁.2]
  have hq : ¬p ∣ Q := by
    intro hh
    have hh' : p ∣ v*P := (Nat.dvd_add_left (dvd_mul_of_dvd_left hr j)).mp
      (by rw [hj];exact dvd_mul_of_dvd_right hh _)
    have hu := (hp.dvd_mul.mp hh').resolve_left hv
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hu hh)
  have hh : 2*u*Q ≡ h*v*Q [MOD p] := by
    rw [← ht]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_add hT
      (dvd_mul_of_dvd_left hr j))).add_right (h*v*Q)
  exact hd (Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hq).gcd_eq_one hh)

end Steps.Spacing
