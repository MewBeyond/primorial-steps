import Steps.TwoBranches

/-! Place the generator equation over the integers and control all denominators. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid

lemma clear_poly (H : ℚ[X]) : ∃ d : ℤ, d ≠ 0 ∧ ∃ T : ℤ[X],
    T.map (Int.castRingHom ℚ) = C (d:ℚ)*H := by
  induction H using Polynomial.induction_on with
  | C c =>
    refine ⟨c.den,Int.ofNat_ne_zero.mpr c.den_ne_zero,C c.num,?_⟩
    rw [map_C,← map_mul,Int.cast_natCast,Rat.den_mul_eq_num]
    rfl
  | add p q ih ig =>
    obtain ⟨a,ha,A,hA⟩ := ih
    obtain ⟨b,hb,B,hB⟩ := ig
    refine ⟨a*b,mul_ne_zero ha hb,C b*A+C a*B,?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,hA,hB,map_C,map_C,
      Int.cast_mul,map_mul]
    simp only [Int.coe_castRingHom]
    ring
  | monomial n c ih =>
    obtain ⟨a,ha,A,hA⟩ := ih
    refine ⟨a,ha,A*X,?_⟩
    rw [Polynomial.map_mul,hA,map_X,pow_succ]
    ring

lemma generator_equation {H : ℚ[X]} (h : 0 < H.natDegree) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ T : ℤ[X], 0 < T.natDegree ∧
    ∀ (x : ℤ) (p : ℕ), IsCoprime d (p:ℤ) → (p:ℤ) ∣ T.eval x →
      Red p (H.eval (x:ℚ)) 0 := by
  obtain ⟨d,hd,T,ht⟩ := clear_poly H
  refine ⟨d,hd,T,?_,fun x p hp he => ⟨d,T.eval x,hp,?_,?_⟩⟩
  · rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective T,ht,
      natDegree_C_mul (show (d:ℚ) ≠ 0 by exact_mod_cast hd)]
    exact h
  · rw [← specialise,ht,eval_mul,eval_C]
  rw [mul_zero]
  exact Int.modEq_zero_iff_dvd.mpr he

lemma good_specialization (G : ℚ[X]) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (x : ℤ) (p : ℕ), 0 < p → IsCoprime d (p:ℤ) →
      ∃ a : ℕ, Red p (G.eval (x:ℚ)) a := by
  obtain ⟨d,hd,h⟩ := denominators G
  refine ⟨d,hd,fun x p hp hg => ?_⟩
  obtain ⟨b,hb⟩ := h x
  obtain ⟨a,_,ha⟩ := solve_linear hp hg b
  exact ⟨a,d,b,hg,hb,ha.symm⟩

end Steps.Factors
