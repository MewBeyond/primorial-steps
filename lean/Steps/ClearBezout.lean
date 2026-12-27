import Steps.AffineSplit

/-! Clear a rational Bezout identity once, before specializing. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial
open Filter

def Reduced (F : ℤ[X]) : Prop :=
  IsCoprime (F.map (Int.castRingHom ℚ)) (derivative (F.map (Int.castRingHom ℚ)))

lemma denominators (P : ℚ[X]) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x : ℤ, ∃ a : ℤ, (d:ℚ)*P.eval (x:ℚ) = a := by
  induction P using Polynomial.induction_on with
  | C a =>
    refine ⟨a.den,Int.ofNat_ne_zero.mpr a.den_ne_zero,fun x => ⟨a.num,?_⟩⟩
    rw [eval_C,Int.cast_natCast,Rat.den_mul_eq_num]
  | add p r ih ig =>
    obtain ⟨d,hd,h₁⟩ := ih
    obtain ⟨e,he,h₂⟩ := ig
    refine ⟨d*e,mul_ne_zero hd he,fun x => ?_⟩
    obtain ⟨a,ha⟩ := h₁ x
    obtain ⟨b,hb⟩ := h₂ x
    refine ⟨e*a+d*b,?_⟩
    rw [eval_add,Int.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,← ha,← hb]
    ring
  | monomial n a ih =>
    obtain ⟨d,hd,h⟩ := ih
    refine ⟨d,hd,fun x => ?_⟩
    obtain ⟨u,hu⟩ := h x
    exact ⟨u*x,by rw [pow_succ,← mul_assoc,eval_mul,eval_X,← mul_assoc,hu,Int.cast_mul]⟩

lemma specialise (F : ℤ[X]) (x : ℤ) :
    (F.map (Int.castRingHom ℚ)).eval (x:ℚ) = ((F.eval x:ℤ):ℚ) := by
  rw [eval_map]
  exact eval₂_at_apply (Int.castRingHom ℚ) x

lemma constant_bezout {F : ℤ[X]} (hf : Reduced F) :
    ∃ R : ℤ, R ≠ 0 ∧ Bezout F R := by
  obtain ⟨P,Q,h⟩ := hf
  rw [derivative_map] at h
  obtain ⟨d,hd,h₁⟩ := denominators P
  obtain ⟨e,he,h₂⟩ := denominators Q
  refine ⟨d*e,mul_ne_zero hd he,fun x => ?_⟩
  obtain ⟨u,hu⟩ := h₁ x
  obtain ⟨v,hv⟩ := h₂ x
  refine ⟨e*u,d*v,?_⟩
  have ht := congrArg (fun p : ℚ[X] => p.eval (x:ℚ)) h
  simp only [eval_add,eval_mul,specialise,eval_one] at ht
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [← hu,← hv]
  linear_combination (d:ℚ)*e*ht

end Steps.Grid
