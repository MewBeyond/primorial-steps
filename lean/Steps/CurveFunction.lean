import Steps.BoxEval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.ModEq

/-! Closure of integer polynomial functions under the operations used in the lift. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {M : ℤ} {g : ℕ → ℤ → ℤ}
  {x t z v c p : ℤ} {n j e i k : ℕ}

def IntegralPoly (f : ℤ → ℤ) := ∃ P : Polynomial ℤ, ∀ x : ℤ, f x = P.eval x

lemma constant_poly (a : ℤ) : IntegralPoly (fun _ => a) :=
  ⟨Polynomial.C a,fun x => by simp⟩

lemma identity_poly : IntegralPoly (fun x => x) := ⟨Polynomial.X,fun x => by simp⟩

variable {f h : ℤ → ℤ}

lemma IntegralPoly.add (hf : IntegralPoly f) (hh : IntegralPoly h) :
    IntegralPoly (fun x => f x + h x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hh
  exact ⟨P+Q,fun x => by simp only [hP,hQ,Polynomial.eval_add]⟩

lemma IntegralPoly.sub (hf : IntegralPoly f) (hh : IntegralPoly h) :
    IntegralPoly (fun x => f x - h x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hh
  exact ⟨P-Q,fun x => by simp only [hP,hQ,Polynomial.eval_sub]⟩

lemma IntegralPoly.mul (hf : IntegralPoly f) (hh : IntegralPoly h) :
    IntegralPoly (fun x => f x * h x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hh
  exact ⟨P*Q,fun x => by simp only [hP,hQ,Polynomial.eval_mul]⟩

lemma IntegralPoly.pow (hf : IntegralPoly f) (n : ℕ) :
    IntegralPoly (fun x => f x ^ n) := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨P^n,fun x => by simp only [hP,Polynomial.eval_pow]⟩

lemma IntegralPoly.respects (hf : IntegralPoly f) (he : x ≡ z [ZMOD p]) :
    f x ≡ f z [ZMOD p] := by
  obtain ⟨P,hP⟩ := hf
  rw [hP,hP,Int.modEq_iff_dvd]
  exact (Int.modEq_iff_dvd.mp he).trans (Polynomial.sub_dvd_eval_sub _ _ _)

def form (n : ℕ) (g : ℕ → ℤ → ℤ) (x t : ℤ) := valAt (n+1) (fun j => g j x) t

lemma form_step (g : ℕ → ℤ → ℤ) (x t : ℤ) (n : ℕ) :
    form (n+1) g x t = form n g x t + t^(n+1)*g (n+1) x := val_succ _ _ _

lemma form_const (g : ℕ → ℤ → ℤ) (x t : ℤ) : form 0 g x t = g 0 x := val_one _ _

def Family (n : ℕ) (g : ℕ → ℤ → ℤ) := ∀ j ≤ n, IntegralPoly (g j)

lemma Family.restrict (hg : Family (n+1) g) : Family n g :=
  fun j hj => hg j (by omega)

lemma Family.apply (hg : Family n g) (hf : IntegralPoly f) :
    IntegralPoly (fun x => form n g x (f x)) := by
  induction n with
  | zero => simp only [form_const]; exact hg _ le_rfl
  | succ n ih =>
    simp only [form_step]
    exact (ih hg.restrict).add ((hf.pow _).mul (hg _ le_rfl))


end

end Steps.Curve
