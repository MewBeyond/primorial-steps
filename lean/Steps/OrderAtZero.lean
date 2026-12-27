import Steps.Rotation

/-! Integrated vanishing over the integers, with no loss in the leading factor. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical
open Polynomial

noncomputable section

lemma cyc_div {R : Type} [CommRing R] (a b c : R) (n : ℕ) :
    a ∣ cyc a b c n := by
  induction n using Nat.twoStepInduction with
  | zero => exact dvd_refl _
  | one =>
    rw [cyc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self a (by decide : 3 ≠ 0)) _) _
  | more n h₀ h₁ =>
    rw [cyc]
    exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₀ _)

lemma integrated {f : ℤ[X]} {t : ℕ} (hf : X ∣ f) (ht : X^t ∣ derivative f) :
    X^(t+1) ∣ f := by
  rw [X_pow_dvd_iff]
  intro i hi
  obtain _|i := i
  · exact X_dvd_iff.mp hf
  have hh := X_pow_dvd_iff.mp ht i (by omega)
  rw [coeff_derivative] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by positivity)

lemma gain_order {f A B : ℤ[X]} {l : ℕ} (hf : X ∣ f) (ha : ¬X ∣ A)
    (hh : X^l ∣ A*derivative f-B*f) : X^(l+1) ∣ f := by
  induction l with
  | zero => simpa using hf
  | succ l ih =>
    have hv := ih ((pow_dvd_pow _ (by omega : l ≤ l+1)).trans hh)
    apply integrated hf
    exact prime_X.pow_dvd_of_dvd_mul_left _ ha
      ((dvd_sub_left (dvd_mul_of_dvd_right hv _)).mp hh)

theorem z_power {b : ℤ} (hb : b ≠ 0) (n : ℕ) : X^(2*n+1) ∣ Z b n := by
  induction n with
  | zero => simp [Z,cyc]
  | succ n ih =>
    apply gain_order (f := Z b (n+1)) (B := (3*(n+1:ℤ[X])+1)*(2*X+C b)) (A := 2*radius b) (cyc_div _ _ _ _)
    · intro h
      have hh := (evalRingHom (0:ℤ)).map_dvd h
      simp [radius,hb] at hh
    rw [flow_main]
    have hh : X ∣ E b := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hd : X^(2*(n+1)) ∣ E b*Z b n := by
      rw [show 2*(n+1) = (2*n+1)+1 by omega,_root_.pow_succ']
      exact mul_dvd_mul hh ih
    rw [sub_right_comm,sub_self,zero_sub,mul_assoc]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hd _)

end

end Steps.Spacing.Mark
