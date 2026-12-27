import Steps.TreeKernel

/-! The inside and outside polynomial power factors. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting

variable {r n : ℕ} {S : ℚ[X]}

lemma outer (hr : 0 < r) (h : Kernel r n S) : (X-1)^(n+1) ∣ X*S^r-1 := by
  obtain ⟨_,hs,c,_,he⟩ := h
  apply flat_one
  · simp [hs]
  have hv : S^r = S^(r-1)*S := by rw [← pow_succ,Nat.sub_add_cancel hr]
  rw [derivative_sub,derivative_one,derivative_mul,derivative_X,derivative_pow,hv]
  refine ⟨C c*S^(r-1),?_⟩
  linear_combination S^(r-1)*he

noncomputable def inner (r : ℕ) (S : ℚ[X]) := X*S.comp (X^r)

lemma inside (hr : 0 < r) (h : Kernel r n S) :
    ∃ c : ℚ, c ≠ 0 ∧ derivative (inner r S) = C c*(X^r-1)^n := by
  obtain ⟨_,_,c,hc,he⟩ := h
  refine ⟨c,hc,?_⟩
  have ht := congrArg (fun A : ℚ[X] => A.comp (X^r)) he
  simp only [add_comp,mul_comp,C_comp,X_comp,pow_comp,sub_comp,one_comp] at ht
  have hp : (X:ℚ[X])^r = X*X^(r-1) := by
    rw [← _root_.pow_succ',Nat.sub_add_cancel hr]
  rw [inner,derivative_mul,derivative_X,derivative_comp,derivative_pow,derivative_X]
  rw [show C (r:ℚ)*X^r = C (r:ℚ)*(X*X^(r-1)) from congrArg _ hp] at ht
  linear_combination ht

lemma inner_facts (hr : 0 < r) (h : Kernel r n S) :
    (inner r S).eval 0 = 0 ∧ (inner r S).eval 1 = 1 ∧
    (inner r S).natDegree = r*n+1 ∧ X^r-1 ∣ inner r S-X ∧
    (X^r-1)^(n+1) ∣ (inner r S)^r-1 := by
  have hs := h.2.1
  have hd : (S.comp (X^r)).natDegree = n*r := by rw [natDegree_comp,h.1,natDegree_X_pow]
  have hn : S.comp (X^r) ≠ 0 := by
    intro he
    have he' := congrArg (fun p : ℚ[X] => p.eval 1) he
    simp [eval_comp,hs] at he'
  unfold inner
  refine ⟨by simp,by simp [eval_comp,hs],?_,?_,?_⟩
  · rw [natDegree_mul X_ne_zero hn,hd,natDegree_X,add_comm,mul_comm]
  · obtain ⟨V,hv⟩ := (kernel_eval h).2
    have he := congrArg (fun p : ℚ[X] => p.comp (X^r)) hv
    simp only [sub_comp,X_comp,one_comp,mul_comp] at he
    refine ⟨X*V.comp (X^r),?_⟩
    linear_combination X*he
  obtain ⟨V,hv⟩ := outer hr h
  have he := congrArg (fun p : ℚ[X] => p.comp (X^r)) hv
  simp only [sub_comp,X_comp,one_comp,mul_comp,pow_comp] at he
  rw [mul_pow,he]
  exact dvd_mul_right ..

end Steps.Tree
