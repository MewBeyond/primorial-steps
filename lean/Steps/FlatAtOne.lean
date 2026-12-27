import Steps.IteratedGain

/-! Extract the full power at a distinguished point using the derivative. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting

lemma X_ne : (X:ℚ[X])-1 ≠ 0 := by
  have h := natDegree_X_sub_C (1:ℚ)
  rw [C_1] at h
  intro he
  rw [he,natDegree_zero] at h
  omega

lemma factor_one {P : ℚ[X]} (h : P.eval 1 = 0) : X-1 ∣ P := by
  simpa [h] using (X_sub_C_dvd_sub_C_eval (p := P) (a := 1))

lemma diff_one (n : ℕ) (Z : ℚ[X]) :
    derivative ((X-1)^(n+1)*Z) = (X-1)^n*(C ((n:ℚ)+1)*Z + (X-1)*derivative Z) := by
  rw [derivative_mul,derivative_pow_succ,derivative_sub,derivative_X,derivative_one,pow_succ]
  ring

lemma flat_one {P : ℚ[X]} (n : ℕ) (h : P.eval 1 = 0) (hd : (X-1)^n ∣ derivative P) :
    (X-1)^(n+1) ∣ P := by
  induction n with
  | zero => simpa using factor_one h
  | succ n ih =>
    obtain ⟨Z,hz⟩ := ih ((pow_dvd_pow _ (by omega : n ≤ n+1)).trans hd)
    rw [hz,diff_one,pow_succ] at hd
    have he := (mul_dvd_mul_iff_left (pow_ne_zero n X_ne)).mp hd
    have hg := (dvd_add_left (dvd_mul_right (X-1) (derivative Z))).mp he
    obtain ⟨W,hw⟩ := hg
    have hv := congrArg (fun Q : ℚ[X] => Q.eval 1) hw
    simp only [eval_mul,eval_C,eval_sub,eval_X,eval_one,sub_self,zero_mul] at hv
    obtain ⟨V,hv'⟩ := factor_one ((mul_eq_zero.mp hv).resolve_left (by positivity))
    refine ⟨V,?_⟩
    rw [hz,hv',pow_succ _ (n+1),mul_assoc]

lemma strip_one {P R : ℚ[X]} {k : ℕ} (hk : 0 < k) (h : P.eval 1 = 0)
    (hd : derivative P = (X-1)^(k-1)*R) :
    ∃ W : ℚ[X], P = (X-1)^k*W ∧ C (k:ℚ)*W+(X-1)*derivative W = R := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one] at hd
  obtain ⟨W,hw⟩ := flat_one n h (by rw [hd];exact dvd_mul_right ..)
  refine ⟨W,hw,?_⟩
  rw [hw,diff_one] at hd
  rw [Nat.cast_succ]
  exact mul_left_cancel₀ (pow_ne_zero n X_ne) hd

end Steps.Tree
