import Steps.PowerRemainder

/-! The difference between the Abel kernel and its first derivative contributes
    a holomorphic function even for linearly growing coefficients. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def LinearBound (E : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → ‖E n‖ ≤ C * n

def correction (E : ℕ → ℝ) (s : ℂ) := ∑' n, (E n : ℂ)*residual n s

lemma residual_diff (n : ℕ) : Differentiable ℂ (residual n) := by
  intro s
  by_cases hn : n = 0
  · simp [hn,show residual 0 = fun _ => 0 by ext; simp [residual]]
  have hp : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp' : (↑(n+1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold residual kernel
  simp only [if_neg hn]
  exact ((differentiableAt_id.neg.const_cpow (Or.inl hp)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl hp'))).sub
      (differentiableAt_id.mul ((differentiableAt_id.neg.sub_const _).const_cpow (Or.inl hp)))

lemma correction_diff {E : ℕ → ℝ} (h : LinearBound E) :
    DifferentiableOn ℂ (correction E) disc := by
  obtain ⟨C,hC,hE⟩ := h
  have hh : Summable fun n : ℕ => (n:ℝ)^(-(3/2:ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  have hb : ∀ n : ℕ, ∀ s ∈ disc, ‖(E n : ℂ) * residual n s‖ ≤
      C * 6 * (n : ℝ)^(-(3/2:ℝ)) := by
    intro n s hs
    by_cases hn : n = 0
    · rw [residual,if_pos hn,mul_zero,norm_zero]; positivity
    rw [norm_mul,Complex.norm_real]
    refine (mul_le_mul (hE n hn) (residual_bound hs hn) (norm_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    rw [show -(3/2:ℝ) = -(5/2:ℝ)+1 by ring,Real.rpow_add_one
      (show (n:ℝ) ≠ 0 by exact_mod_cast hn)]
    ring
  exact Complex.differentiableOn_tsum_of_summable_norm (hh.mul_left (C*6))
    (fun n => (differentiable_const _ |>.mul (residual_diff n)).differentiableOn) disc_open hb

lemma linear_conv {E : ℕ → ℝ} (h : LinearBound E) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (coeff E) s := by
  obtain ⟨C,_,hE⟩ := h
  rw [coeff_iff]
  have hm : Summable fun n : ℕ => (n:ℝ)^(-s.re) := Real.summable_nat_rpow.mpr (by linarith)
  apply Summable.of_norm_bounded_eventually (hm.mul_left C)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (wt_nn _ _))]
  refine (mul_le_mul_of_nonneg_right (hE _ hn.ne') (wt_nn _ _)).trans (le_of_eq ?_)
  rw [wt,Real.rpow_sub_one (show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne')]
  have hh : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end

end Steps.Inverse
