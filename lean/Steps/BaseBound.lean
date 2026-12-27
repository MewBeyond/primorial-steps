import Steps.SlowLog
import Steps.ZeroCriterion

/-! A direct lower bound on the base line, uniform in the character. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse DirichletCharacter Finset
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

lemma small_term {s : ℂ} (hs : s.re = 3) {w : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖w * (↑(n+1+1):ℂ)^(-s)‖ ≤
      (((n:ℝ)+1)⁻¹ - ((n:ℝ)+1+1)⁻¹)/2 := by
  rw [norm_mul,← ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos
    (by exact_mod_cast Nat.succ_pos (n+1)),neg_re,hs]
  apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (↑(n+1+1):ℝ)^(-(3:ℝ)))).trans
  rw [Real.rpow_neg (by positivity),show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  push_cast
  field_simp
  nlinarith [sq_nonneg (n:ℝ)]

lemma finite_lower {s : ℂ} (hs : s.re = 3) (a : ℕ → ℂ) (ha : a 1 = 1)
    (hb : ∀ i, ‖a i‖ ≤ 1) (n : ℕ) :
    ‖total a s (n+1)-1‖ ≤ (1-((n:ℝ)+1)⁻¹)/2 := by
  induction n with
  | zero =>
    simp [total,show Ico 1 (0+1+1) = ({1}:Finset ℕ) by decide,ha]
  | succ n ih =>
    have he : total a s (n+1+1) - 1 =
        (total a s (n+1)-1) + a (n+1+1) * (↑(n+1+1):ℂ)^(-s) := by
      unfold total
      rw [sum_Ico_succ_top (by omega : 1 ≤ n+1+1)]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add ih (small_term hs (hb _) n)).trans ?_)
    push_cast
    linarith

theorem L_base {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    BaseSize (LFunction χ) := by
  intro s hs
  have hh : 1 < s.re := by linarith
  have h := total_limit (LSeriesSummable_of_one_lt_re χ hh)
  rw [LFunction_eq_LSeries χ hh]
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (h.comp (tendsto_add_atTop_nat 1)).norm
  refine Eventually.of_forall fun n => ?_
  have hu := finite_lower hs (fun i => χ i) (by simp) (fun i => χ.norm_le_one _) n
  have hm := norm_sub_le (total (fun i => χ i) s (n+1)) (total (fun i => χ i) s (n+1)-1)
  rw [sub_sub_cancel,norm_one] at hm
  change 1/2 ≤ ‖total (fun i => χ i) s (n+1)‖
  linarith [show 0 ≤ ((n:ℝ)+1)⁻¹ by positivity]

end

end Steps.Contour
