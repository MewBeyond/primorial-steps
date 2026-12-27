import Steps.PowerKernel

/-! A smaller rational factor from one of the distinguished values. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting

lemma unit_constant (P : ℚ[X]) {c : ℚ} (hc : c ≠ 0) : IsCoprime (C c) P :=
  ⟨C c⁻¹,0,by rw [zero_mul,add_zero,← C_mul,inv_mul_cancel₀ hc,C_1]⟩

lemma geometric {r : ℕ} (hr : 0 < r) :
    ∃ T : ℚ[X], X^r-1 = (X-1)*T ∧ IsCoprime (X-1) T := by
  obtain ⟨T,ht⟩ := factor_one (P := X^r-1) (by simp)
  have he := congrArg (fun P : ℚ[X] => (derivative P).eval 1) ht
  simp [derivative_mul,derivative_pow] at he
  obtain ⟨A,ha⟩ := factor_one (P := T-C (r:ℚ)) (by rw [eval_sub,eval_C];exact sub_eq_zero.mpr he.symm)
  refine ⟨T,ht,?_⟩
  have hc := (unit_constant (X-1) (by positivity : (r:ℚ) ≠ 0)).symm.add_mul_left_right A
  rwa [show C (r:ℚ)+(X-1)*A = T by rw [← ha];ring] at hc

lemma coprime_leaf {r : ℕ} {T G : ℚ[X]} (hh : X^r-1 = (X-1)*T)
    (hc : IsCoprime (X-1) T) (hg : X^r-1 ∣ G-X) : IsCoprime (G-1) T := by
  obtain ⟨B,hb⟩ := hg
  rw [hh] at hb
  rw [show G-1 = (X-1)+T*((X-1)*B) by linear_combination hb]
  exact hc.add_mul_left_left _

lemma separable_leaf {W T : ℚ[X]} {c : ℚ} {k : ℕ}
    (hc : c ≠ 0) (hg : IsCoprime W T)
    (he : C (k:ℚ)*W+(X-1)*derivative W = C c*T^(k-1)) : W.Separable := by
  have h := (unit_constant W hc).symm.mul_right (hg.pow_right (n := k-1))
  obtain ⟨u,v,hv⟩ := h
  rw [← he] at hv
  exact ⟨u+v*C (k:ℚ),v*(X-1),by linear_combination hv⟩

end Steps.Tree
