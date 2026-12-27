import Steps.OrdinaryGrowth

/-! An elementary periodic remainder for all characters including the principal one. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse DirichletCharacter Finset
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def meanValue := pref (fun i => χ i) q / q
def centeredSum := err (pref (fun i => χ i)) (meanValue χ)
def regularPart := transform (centeredSum χ)

lemma centered_period (n : ℕ) : centeredSum χ (n+q) = centeredSum χ n := by
  have he : pref (fun i => χ i) (n+q) =
      pref (fun i => χ i) q + pref (fun i => χ i) n := by
    have h := sum_Ico_consecutive (fun i : ℕ => χ i) (m:=1) (n:=q+1) (k:=n+q+1)
      (by omega) (by omega)
    unfold pref
    rw [← h]
    congr 1
    rw [show q+1=1+q by omega,show n+q+1=n+1+q by omega,← sum_Ico_add']
    simp
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [centeredSum,err,err,he,Nat.cast_add,mul_add,meanValue,div_mul_cancel₀ _ hq]
  ring

lemma period_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖centeredSum χ n‖ ≤ C := by
  refine ⟨∑ i ∈ range q, ‖centeredSum χ i‖,sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n q with h|h
    · exact single_le_sum (f:=fun i => ‖centeredSum χ i‖) (fun _ _ => norm_nonneg _)
        (mem_range.mpr h)
    have he := centered_period χ (n-q)
    rw [Nat.sub_add_cancel h] at he
    rw [he]
    exact ih (n-q) (by have := NeZero.pos q; omega)

lemma period_moment : Moment (centeredSum χ) := by
  obtain ⟨C,_,hc⟩ := period_bounded χ
  exact (moment_const C).major (Eventually.of_forall hc)

lemma regular_part_diff : DifferentiableOn ℂ (regularPart χ) region :=
  fun _ hz => (transform_diff (period_moment χ) hz).differentiableWithinAt

lemma regular_part_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 1/2 < z.re → z.re ≤ 6 →
      ‖regularPart χ z‖ ≤ K * height z.im := by
  obtain ⟨C,hc,hb⟩ := period_bounded χ
  have hm := mass_nonneg
  refine ⟨C*6*massBound,by positivity,?_⟩
  intro z hl hu
  have he : ‖regularPart χ z‖ ≤ (C*‖z‖)*massBound := by
    apply norm_of_series
    intro n
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (hb _) (kernel_uniform hl _) (norm_nonneg _) hc
  exact he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (strip_norm hl hu).1 hc) hm).trans_eq (by ring))

lemma mean_identity {s : ℂ} (hs : 2 < s.re) :
    regularPart χ s + meanValue χ * riemannZeta s = LFunction χ s := by
  have h : Steps.Slope.units 1 = {1} := by decide +kernel
  have h0 : combined (1 : DirichletCharacter ℂ 1) 1 (fun i => χ i) =
      pref (fun i => χ i) := by
    funext n
    simp [combined,h,MulChar.one_apply (isUnit_of_subsingleton _)]
  have hm : Moment (err (combined (1 : DirichletCharacter ℂ 1) 1 (fun i => χ i)) (meanValue χ)) :=
    h0.symm ▸ period_moment χ
  have hh : 1 < s.re := by linarith
  have hu := factorization (1 : DirichletCharacter ℂ 1) 1 _ (meanValue χ) hm hs
    (LSeriesSummable_of_one_lt_re χ hh)
  rw [LFunction_eq_LSeries χ hh]
  simpa [h0,truncation,h,regularPart,centeredSum,
    MulChar.one_apply (isUnit_of_subsingleton _)] using hu

end

end Steps.Contour
