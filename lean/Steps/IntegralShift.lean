import Steps.HighDigit

/-! First order expansions at an arbitrary integral modulus. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial

lemma expansion (f : ℤ[X]) (x y : ℤ) :
    ∃ z : ℤ, f.eval (x+y) = f.eval x + y*(derivative f).eval x + y^2*z := by
  induction f using Polynomial.induction_on with
  | C c => exact ⟨0,by simp⟩
  | add p r ih ig =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := ig
    exact ⟨u+v,by rw [eval_add,hu,hv,derivative_add,eval_add,eval_add];ring⟩
  | monomial n c ih =>
    obtain ⟨z,hz⟩ := ih
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,eval_add,eval_mul,hz,eval_X,
      mul_one,eval_mul (p := C c*X^n) (q := X),eval_mul (q := X),eval_X]
    exact ⟨(derivative (C c*X^n)).eval x + (x+y)*z,by ring⟩

lemma linearize (f : ℤ[X]) (x : ℤ) {q y : ℤ} (h : q ∣ y^2) :
    f.eval (x+y) ≡ f.eval x + y*(derivative f).eval x [ZMOD q] := by
  obtain ⟨z,hz⟩ := expansion f x y
  rw [hz]
  simpa using (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h z)).add_left
    (f.eval x+y*(derivative f).eval x)

lemma respects (f : ℤ[X]) {a b q : ℤ} (h : a ≡ b [ZMOD q]) :
    f.eval a ≡ f.eval b [ZMOD q] := by
  induction f using Polynomial.induction_on with
  | C c => simp
  | add p r ih ig => simpa only [eval_add] using ih.add ig
  | monomial n c _ => simp only [eval_mul,eval_C,eval_pow,eval_X]; exact (h.pow _).mul_left _

lemma at_one {q z : ℤ} (k : ℕ) (h : q ∣ z^2) :
    (1+z)^k ≡ 1+k*z [ZMOD q] := by
  have h' := linearize (X^k) 1 h
  simpa [derivative_X_pow,mul_comm z] using h'

end Steps.Grid
