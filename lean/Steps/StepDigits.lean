import Steps.SmallStarts

/-! A unit with nonzero tangent gives any prescribed digit. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def StepExists (D p M : ℕ) : Prop :=
  ∃ a b : ℕ, a^2 = 1+D*b^2 ∧ a ≡ 1 [MOD p*M] ∧ b ≡ M [MOD p*M]

lemma StepExists.up {D p n : ℕ} (hc : p.Coprime 2)
    (h : StepExists D p (p^(n+1))) : StepExists D p (p^(n+2)) := by
  let M := p^(n+1)
  have hg : p ∣ M := dvd_pow_self _ (by omega)
  obtain ⟨a,b,he,ha,hb⟩ := h
  have hd : M ∣ b := (hb.dvd_iff (dvd_mul_left M p)).mpr (dvd_refl M)
  obtain ⟨hx,hy⟩ := unit_tangent (D := D) hg ha hd p
  have hq : (unitPower D a b p).2 ≡ p*M [MOD p*(p*M)] := hy.trans (hb.mul_left' _)
  have hn := unitPower_norm he p
  rw [show p^(n+2) = p*M from pow_succ' _ _]
  exact ⟨_,_,hn,norm_first_digit (rfl : M = p^(n+1)) hc hn (hx.of_mul_right M)
    ((hq.dvd_iff (dvd_mul_left _ _)).mpr (dvd_refl _)),hq⟩

lemma StepExists.digit {D p M : ℕ} (hg : p ∣ M) (h : StepExists D p M) (j : ℕ) :
    ∃ a b : ℕ, a^2 = 1+D*b^2 ∧ a ≡ 1 [MOD p*M] ∧ b ≡ j*M [MOD p*M] := by
  obtain ⟨a,b,he,ha,hb⟩ := h
  have hd : M ∣ b := (hb.dvd_iff (dvd_mul_left M p)).mpr (dvd_refl M)
  obtain ⟨hx,hy⟩ := unit_tangent (D := D) hg ha hd j
  exact ⟨_,_,unitPower_norm he j,hx,(hy.of_mul_left p).trans (hb.mul_left _)⟩

lemma steps5 (n : ℕ) : StepExists 8 5 (5^(n+1)) := by
  induction n with
  | zero => exact ⟨19601,6930,by decide,by decide,by decide⟩
  | succ n ih => exact ih.up (by decide)

lemma steps11 (n : ℕ) : StepExists 3 11 (11^(n+1)) := by
  induction n with
  | zero => exact ⟨137379191137,79315912984,by decide,by decide,by decide⟩
  | succ n ih => exact ih.up (by decide)

lemma shifted_unit {D p M x y : ℕ} (hg : p ∣ M) (h : StepExists D p M)
    (he : x^2=1+D*y^2) (hy : 0 < y) (j : ℕ) :
    ∃ X Y : ℕ, X^2=1+D*Y^2 ∧ 0 < Y ∧ X ≡ x [MOD p] ∧ Y ≡ y [MOD p] ∧
      X ≡ x+D*y*(j*M) [MOD p*M] ∧ Y ≡ y+x*(j*M) [MOD p*M] := by
  obtain ⟨a,b,hn,ha,hb⟩ := h.digit hg j
  have h₁ := (ha.mul_left x).add (hb.mul_left (D*y))
  have h₂ := (ha.mul_left y).add (hb.mul_left x)
  rw [mul_one] at h₁ h₂
  have hz : j*M ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hg _)
  have hp : 0 < a := by nlinarith
  refine ⟨_,_,norm_mul he hn,by positivity,?_,?_,h₁,h₂⟩
  · simpa only [mul_zero,add_zero] using (h₁.of_mul_right M).trans ((hz.mul_left _).add_left x)
  simpa only [mul_zero,add_zero] using (h₂.of_mul_right M).trans ((hz.mul_left _).add_left y)

end Steps.Spacing
