import Steps.ZetaCell

/-! Polynomial growth of the regularized zeta function via elementary summation. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse DirichletCharacter Finset
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

def cellSum (s : ℂ) := ∑' n, cell n s

lemma cellSum_diff : DifferentiableOn ℂ cellSum region := by
  intro s hs
  let U := {z : ℂ | 1/2 < z.re ∧ ‖z‖ < ‖s‖+1}
  have ho : IsOpen U := region_open.inter (isOpen_lt continuous_norm continuous_const)
  have hm : s ∈ U := ⟨hs,by linarith⟩
  let C := (‖s‖+2)*(‖s‖+1)
  have hb : ∀ n, ∀ z ∈ U, ‖cell n z‖ ≤ C*basis n := by
    intro n z hz
    have h := norm_sub_le z 1
    rw [norm_one] at h
    refine (cell_bound hz.1 n).trans (mul_le_mul_of_nonneg_right ?_ (basis_nn _))
    exact mul_le_mul (by linarith [hz.2] : ‖z-1‖ ≤ ‖s‖+2) hz.2.le (norm_nonneg _) (by positivity)
  exact ((Complex.differentiableOn_tsum_of_summable_norm (basis_sum.mul_left C)
    (fun n => (cell_diff n).differentiableOn) ho hb).differentiableAt
      (ho.mem_nhds hm)).differentiableWithinAt

lemma finite_cell (s : ℂ) (N : ℕ) :
    pref (fun n => cell n s) N =
      (s-1)*total 1 s N + ((↑(N+1):ℂ)^(1-s) - 1) := by
  have h := sum_Ico_sub (fun n : ℕ => (n:ℂ)^(1-s)) (by omega : 1 ≤ N+1)
  simp only [Nat.cast_one,one_cpow] at h
  rw [pref,total,← h,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have h0 : n ≠ 0 := by have := mem_Ico.mp hn; omega
  simp [cell,h0]

lemma boundary_power {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => (↑(N+1):ℂ)^(1-s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re-1)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).comp (tendsto_add_atTop_nat 1)
  refine h.congr (fun n => ?_)
  rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.succ_pos n),
    sub_re,one_re,← neg_sub s.re 1]
  rfl

lemma reg_series : Set.EqOn regZeta (fun s => cellSum s + 1) region := by
  apply extend_region reg_entire.differentiableOn (cellSum_diff.add_const _)
  intro s hs
  have hp : 1 < s.re := by linarith
  have hu : Summable (fun n => cell n s) := Summable.of_norm_bounded
    (basis_sum.mul_left _) (cell_bound (by linarith : 1/2 < s.re))
  have h := pref_limit hu (by simp [cell])
  have hl := total_limit (LSeriesSummable_one_iff.mpr hp)
  rw [LSeries_one_eq_riemannZeta hp] at hl
  have ht := (hl.const_mul (s-1)).add ((boundary_power hp).sub_const (1:ℂ))
  have he := tendsto_nhds_unique h (ht.congr fun n => (finite_cell s n).symm)
  rw [reg_eq (fun e => by simp [e] at hp),cellSum,he]
  ring

lemma reg_size : PolynomialSize regZeta := by
  have hm := mass_nonneg
  refine ⟨42*massBound+1,by linarith,?_⟩
  intro s hl hu
  have h := strip_norm hl hu
  have ht := ht_ge s.im
  have hp := ht_pos s.im
  have hs : ‖cellSum s‖ ≤ (‖s-1‖*‖s‖) * massBound := norm_of_series (cell_bound hl)
  have hv := mul_le_mul h.2 h.1 (norm_nonneg _) (by positivity)
  rw [reg_series (show s ∈ region from hl)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  nlinarith [mul_le_mul_of_nonneg_right hv hm]

end

end Steps.Contour
