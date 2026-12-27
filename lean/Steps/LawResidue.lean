import Steps.LawMean
import Steps.APEstimate

/-! Specialization to the von Mangoldt function in residue classes. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse Steps.Slope
open ArithmeticFunction.vonMangoldt
open scoped ArithmeticFunction.vonMangoldt

variable {q : ℕ} [NeZero q]

lemma regular_residue {r : ZMod q} (hr : IsUnit r) :
    RegularAtOne (residueClass r) (phi q)⁻¹ := by
  refine ⟨LFunctionResidueClassAux r,continuousOn_LFunctionResidueClassAux r,?_⟩
  intro s hs
  rw [phi,units_card,ofReal_inv,ofReal_natCast]
  exact eqOn_LFunctionResidueClassAux hr hs

lemma law_range (n : ℕ) : Finset.Ico 1 (n+1) = Finset.Icc 1 n := by
  ext i
  simp only [Finset.mem_Ico,Finset.mem_Icc,Nat.lt_succ_iff]

omit [NeZero q] in
lemma residue_bound (r : ZMod q) (n : ℕ) :
    partialSum (residueClass r) n ≤ Real.log 4 * n := by
  refine le_trans ?_ (psi_bounds n).2
  rw [partialSum,psi,law_range]
  exact Finset.sum_le_sum fun i _ => residueClass_le _ _

omit [NeZero q] in
lemma residue_formula (r n : ℕ) :
    partialSum (residueClass (r:ZMod q)) n = piece q r 1 n := by
  simp only [partialSum,piece,Nat.div_one,law_range,one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [residueClass,Set.indicator,Set.mem_setOf_eq,ZMod.natCast_eq_natCast_iff]

lemma averaged {r : ZMod q} (hr : IsUnit r) :
    Tendsto (fun n : ℕ => (phi q * partialSum (residueClass r) n - n)/(n:ℝ)) atTop (𝓝 0) := by
  have hp := (phi_pos (NeZero.pos q)).ne'
  have h := (mean_value (residueClass_nonneg r) (Real.log_nonneg (by norm_num)) (residue_bound r)
    (regular_residue hr)).const_mul (phi q)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hne : (n:ℝ) ≠ 0 := by positivity
  field_simp

lemma fixed_classes {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r.Coprime q →
      |phi q * piece q r 1 n - n| ≤ ε * n := by
  have hs : ∀ᶠ n : ℕ in atTop, ∀ r ∈ (Finset.univ : Finset (ZMod q)), IsUnit r →
      |(phi q * partialSum (residueClass r) n - n)/(n:ℝ)| < ε := by
    refine (eventually_all_finset _).mpr fun r _ => ?_
    by_cases hr : IsUnit r
    · filter_upwards [Metric.tendsto_nhds.mp (averaged hr) _ he] with n hn _
      simpa only [Real.dist_eq,sub_zero] using hn
    exact Eventually.of_forall fun _ h => (hr h).elim
  filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with n hh hn r hr
  have ht := hh r (Finset.mem_univ _) ((ZMod.isUnit_iff_coprime _ _).mpr hr)
  rw [residue_formula,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),
    div_lt_iff₀ (by positivity : 0 < (n:ℝ))] at ht
  exact ht.le

end

end Steps.PrimeLaw
