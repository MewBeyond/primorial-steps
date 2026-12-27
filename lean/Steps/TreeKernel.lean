import Steps.FlatAtOne

/-! Normalized polynomial kernels for the two levels of the construction. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting

def Kernel (r n : ℕ) (S : ℚ[X]) : Prop :=
  S.natDegree = n ∧ S.eval 1 = 1 ∧
    ∃ c : ℚ, c ≠ 0 ∧ S+C (r:ℚ)*X*derivative S = C c*(X-1)^n

lemma kernel {r : ℕ} (hr : 0 < r) (n : ℕ) : ∃ S : ℚ[X], Kernel r n S := by
  induction n with
  | zero => exact ⟨1,by simp,by simp,1,one_ne_zero,by simp⟩
  | succ n ih =>
    obtain ⟨S,hd,hs,c,hc,he⟩ := ih
    let a := -c/((r:ℚ)*(n+1))
    have ha : a ≠ 0 := by unfold a;exact div_ne_zero (neg_ne_zero.mpr hc) (by positivity)
    have h₁ : c = -((r:ℚ)*(n+1))*a := by
      unfold a;rw [neg_mul,mul_div_cancel₀ _ (by positivity),neg_neg]
    let U : ℚ[X] := C a*(X-1)^(n+1)
    have hu : U.natDegree = n+1 := by
      unfold U
      rw [natDegree_C_mul ha,natDegree_pow,← C_1 (R := ℚ),natDegree_X_sub_C,mul_one]
    refine ⟨S+U,?_,?_,(1+(r:ℚ)*(n+1))*a,mul_ne_zero (by positivity) ha,?_⟩
    · rw [natDegree_add_eq_right_of_natDegree_lt (by omega : S.natDegree < U.natDegree),hu]
    · simp [hs,U]
    unfold U
    rw [derivative_add,derivative_C_mul,derivative_pow_succ,derivative_sub,derivative_X,
      derivative_one,pow_succ]
    rw [h₁,map_mul,map_neg,map_mul] at he
    simp only [map_mul,map_add,C_1] at he ⊢
    linear_combination he

lemma kernel_eval {r n : ℕ} {S : ℚ[X]} (h : Kernel r n S) :
    S ≠ 0 ∧ (X-1) ∣ S-1 := by
  have hf := h.2.1
  exact ⟨fun hz => by rw [hz,eval_zero] at hf;exact zero_ne_one hf,
    factor_one (by rw [eval_sub,hf,eval_one,sub_self])⟩

end Steps.Tree
