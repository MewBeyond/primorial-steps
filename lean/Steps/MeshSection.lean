import Steps.MeshPicking

/-! The logarithmic moment can be taken on the sample indices alone. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


variable {r j : ℕ} {σ : ℝ}

lemma section_control (hr : 0 < r) (hj : 0 < j) (hs : 0 < σ) (E : ℕ → ℝ) :
    sectionSum (fun k => k^r) (fun m => ‖E (pIndex r m)‖ * wt σ m) j ≤
      spanConst r * (‖E j‖ * wt (r*σ) j) := by
  have hle : j^r ≤ (j+1)^r := Nat.pow_le_pow_left (Nat.le_succ _) _
  have hh (m) (hm : m ∈ Finset.Ico (j^r) ((j+1)^r)) :
      ‖E (pIndex r m)‖*wt σ m ≤ ‖E j‖*wt σ (j^r) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    rw [pIndex_of hr hl hu]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hl) (by linarith))
      (norm_nonneg _)
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hle,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (width_bound _ hj)
    (mul_nonneg (norm_nonneg _) (wt_nn _ _))).trans_eq ?_
  rw [← section_weight hr hj σ]
  ring

lemma index_sum (hr : 0 < r) (hs : 0 < σ) {E : ℕ → ℝ}
    (he : Summable fun j => ‖E j‖*wt (r*σ) j) :
    Summable fun m => ‖E (pIndex r m)‖ * wt σ m := by
  have hv : Monotone (fun j : ℕ => j^r) := fun _ _ h => Nat.pow_le_pow_left h r
  have hf (m : ℕ) : 0 ≤ ‖E (pIndex r m)‖ * wt σ m :=
    mul_nonneg (norm_nonneg _) (wt_nn _ _)
  apply (sections_summable hv (power_limit hr) hf).mp
  refine Summable.of_norm_bounded_eventually (he.mul_left (spanConst r)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  rw [Real.norm_of_nonneg (sections_nn _ hf _)]
  exact section_control hr hj hs E


end

end Steps.Sampling
