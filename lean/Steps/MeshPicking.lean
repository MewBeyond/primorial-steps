import Steps.MeshSpan

/-! One arbitrary observation per block, extended constantly across the block. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


variable {r : ℕ} {a : ℕ → ℕ}

lemma Picks.moves (ha : Picks r a) (hr : 0 < r) :
    Moves (1/(r:ℝ)) (fun m => a (pIndex r m)) := by
  refine ⟨spanConst r,by unfold spanConst; positivity,?_⟩
  filter_upwards [(pIndex_limit hr).eventually ha,
    (pIndex_limit hr).eventually (eventually_gt_atTop (0:ℕ))] with m hm hj
  let j := pIndex r m
  obtain ⟨hl,hu⟩ := pIndex_span hr m
  have h₁ : (j:ℝ)^r ≤ (a j:ℝ) := by exact_mod_cast hm.1
  have h₂ : (a j:ℝ) < ((j:ℝ)+1)^r := by exact_mod_cast hm.2
  have h₃ : (j:ℝ)^r ≤ (m:ℝ) := by exact_mod_cast hl
  have h₄ : (m:ℝ) < ((j:ℝ)+1)^r := by exact_mod_cast hu
  have hb : |(a j:ℝ)-m| ≤ ((j:ℝ)+1)^r-(j:ℝ)^r := by
    rw [abs_le]
    constructor <;> linarith
  exact hb.trans ((width_bound r hj).trans (mul_le_mul_of_nonneg_left (power_span hr hl)
    (by unfold spanConst; positivity)))

lemma section_weight {j : ℕ} (hr : 0 < r) (hj : 0 < j) (σ : ℝ) :
    (j:ℝ)^(r-1) * wt σ (j^r) = wt (r*σ) j := by
  have hp : 0 < (j:ℝ) := by positivity
  rw [wt,wt,Nat.cast_pow,← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast,
    ← Real.rpow_add hp,Nat.cast_sub hr,Nat.cast_one]
  congr 1
  ring


end

end Steps.Sampling
