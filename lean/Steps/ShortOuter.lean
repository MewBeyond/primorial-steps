import Steps.ShortMove

/-! The outer polynomials in the two specializations. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing
open Steps.Coeffs
open UniqueFactorizationMonoid

lemma simple_outer : Kernel 7 (1-1) 1 ∧ Clears 1 1 :=
  ⟨⟨by simp,by simp,1,one_ne_zero,by simp⟩,fun _ => ⟨1,by simp⟩⟩

noncomputable def quadratic : ℚ[X] :=
  C (5/81)*X^2-C (19/81)*X+C (95/81)

lemma second_outer : Kernel 9 (3-1) quadratic ∧ Clears 81 quadratic := by
  refine ⟨⟨?_,?_,95/81,by norm_num,?_⟩,fun x => ⟨5*x^2-19*x+95,?_⟩⟩
  · have h₁ : (C (5/81:ℚ)*X^2).natDegree = 2 := by
      rw [natDegree_C_mul (by norm_num),natDegree_X_pow]
    have h₂ : (C (19/81:ℚ)*X).natDegree = 1 := by
      rw [natDegree_C_mul (by norm_num),natDegree_X]
    have h₃ := natDegree_sub_eq_left_of_natDegree_lt (h₂.trans_lt (by rw [h₁];decide))
    unfold quadratic
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,h₃,h₁];decide),h₃,h₁]
  · norm_num [quadratic]
  · simp only [quadratic,derivative_add,derivative_sub,derivative_mul,
      derivative_C,derivative_X,derivative_pow]
    norm_num
    rw [show (5/81:ℚ) = 5*(1/81) by norm_num,
      show (19/81:ℚ) = 19*(1/81) by norm_num,
      show (95/81:ℚ) = 95*(1/81) by norm_num]
    simp only [map_mul,map_ofNat]
    ring
  simp only [quadratic,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
  push_cast
  ring

end Steps.Tree
