import Steps.ComposeShift

/-! One free multiple fixes the congruence and the direction at infinity. -/

namespace Steps.Lifting

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors

lemma short_comp {P : ℚ[X]} (hp : P.Separable) {k : ℕ} (hk : 1 ≤ k)
    (hd : 0 < P.natDegree) : ∃ H : ℚ[X], H.natDegree < k*P.natDegree ∧ P^k ∣ P.comp H := by
  obtain ⟨A,ha⟩ := lift_comp hp hk
  have h : (P^k).natDegree ≠ 0 := by rw [natDegree_pow];positivity
  have hh := natDegree_mod_lt A h
  rw [natDegree_pow] at hh
  refine ⟨A%P^k,hh,?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div,sub_eq_add_neg,← mul_neg]
  exact shift_preserves ha _

lemma directional {m : ℕ} (hm : 0 < m) (x y : ℚ) (hy : y ≠ 0) :
    ∃ z : ℤ, 0 < (x+m*z)*y := by
  have hp : (0:ℚ) < m := by positivity
  rcases lt_or_gt_of_ne hy with h|h
  · obtain ⟨z,hz⟩ := exists_int_lt (-x/(m:ℚ))
    have ht := (lt_div_iff₀ hp).mp hz
    exact ⟨z,mul_pos_of_neg_of_neg (by linarith) h⟩
  obtain ⟨z,hz⟩ := exists_int_gt (-x/(m:ℚ))
  have ht := (div_lt_iff₀ hp).mp hz
  exact ⟨z,mul_pos (by linarith) h⟩

lemma directed_lift {P : ℚ[X]} {k m : ℕ} (a : ℕ) (hk : 1 ≤ k) (hm : 0 < m)
    (hd : 0 < P.natDegree) (hp : P.Separable) {c : ℚ} (hc : P.eval c ≠ 0) :
    ∃ Y : ℚ[X], Y.natDegree = k*P.natDegree ∧ 0 < Y.leadingCoeff ∧ P^k ∣ P.comp Y ∧
      ∃ z : ℤ, Y.eval c = a+m*z := by
  obtain ⟨H,hh,h⟩ := short_comp hp hk hd
  have hl := leadingCoeff_ne_zero.mpr (show P ≠ 0 by
    intro h';rw [h',natDegree_zero] at hd;omega)
  obtain ⟨z,hz⟩ := directional hm ((a:ℚ)-H.eval c) (P.leadingCoeff^k/(P.eval c)^k)
    (div_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hc))
  let b := ((a:ℚ)-H.eval c+m*z)/(P.eval c)^k
  have hb : 0 < P.leadingCoeff^k*b := by
    unfold b
    rw [show P.leadingCoeff^k*((↑a-eval c H+↑m*↑z)/eval c P^k) =
        (↑a-eval c H+↑m*↑z)*(P.leadingCoeff^k/eval c P^k) by ring]
    exact hz
  have hb' := right_ne_zero_of_mul hb.ne'
  have he : (P^k*C b).natDegree = k*P.natDegree := by
    rw [mul_comm,natDegree_C_mul hb',natDegree_pow]
  have ht := hh.trans_eq he.symm
  refine ⟨H+P^k*C b,?_,?_,shift_preserves h _,z,?_⟩
  · exact (natDegree_add_eq_right_of_natDegree_lt ht).trans he
  · rwa [leadingCoeff_add_of_degree_lt (degree_lt_degree ht),leadingCoeff_mul,leadingCoeff_C,
      leadingCoeff_pow]
  rw [eval_add,eval_mul,eval_C,eval_pow]
  unfold b
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hc)]
  ring

end Steps.Lifting
