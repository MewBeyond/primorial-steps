import Steps.PowerDivisors
import Mathlib.RingTheory.Polynomial.Radical

/-! Polynomial lifting with the whole of P as modulus. -/

namespace Steps.Lifting

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors

lemma shift_comp (P A B : ℚ[X]) :
    ∃ Z : ℚ[X], P.comp (A+B) = P.comp A+B*(derivative P).comp A+B^2*Z := by
  induction P using Polynomial.induction_on with
  | C c => exact ⟨0,by simp⟩
  | add p q ih ig =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := ig
    exact ⟨u+v,by rw [add_comp,hu,hv,derivative_add,add_comp,add_comp];ring⟩
  | monomial n c ih =>
    obtain ⟨u,hu⟩ := ih
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,add_comp,mul_comp,hu,
      X_comp,mul_comp _ X,mul_comp _ X,X_comp]
    exact ⟨(derivative (C c*X^n)).comp A+(A+B)*u,by ring⟩

lemma shift_preserves {P A Q : ℚ[X]} (h : Q ∣ P.comp A) (B : ℚ[X]) :
    Q ∣ P.comp (A+Q*B) := by
  obtain ⟨Z,hz⟩ := shift_comp P A (Q*B)
  rw [hz]
  exact dvd_add (dvd_add h (dvd_mul_of_dvd_left (dvd_mul_right ..) _))
    (dvd_mul_of_dvd_left ((dvd_mul_right ..).trans (dvd_pow_self _ (by decide))) _)

lemma lift_comp {P : ℚ[X]} (hp : P.Separable) {k : ℕ} (hk : 1 ≤ k) :
    ∃ A : ℚ[X], P^k ∣ P.comp A := by
  induction k,hk using Nat.le_induction with
  | base => exact ⟨X,by simp⟩
  | succ i hi ih =>
    obtain ⟨A,hA⟩ := ih
    have h₁ : IsCoprime (P.comp A) ((derivative P).comp A) :=
      ((separable_def P).mp hp).map (compRingHom A)
    obtain ⟨a,b,he⟩ := h₁.of_isCoprime_of_dvd_left ((dvd_pow_self P (by omega : i ≠ 0)).trans hA)
    obtain ⟨u,hu⟩ := hA
    obtain ⟨Z,hz⟩ := shift_comp P A (-(P^i*u*b))
    refine ⟨A+ -(P^i*u*b),?_⟩
    rw [hz,hu]
    refine dvd_add ?_ ?_
    · refine ⟨u*a,?_⟩
      rw [pow_succ]
      linear_combination -(P^i*u)*he
    rw [neg_sq,mul_pow,mul_pow,← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow P (by omega : i+1 ≤ i*2)) _) _) _

end Steps.Lifting
