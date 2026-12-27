import Steps.RunBlocks
import Steps.RunTheorem

/-! Power intervals occur with positive lower density among the blocks themselves. -/

namespace Steps.Slope.Race

open Filter Topology Finset Steps.Inverse Steps.Contour Steps.Sampling
open scoped Classical BigOperators

noncomputable section

variable {r : ℕ} {B : Finset ℕ} {z : ℕ × ℕ}

def BlockHolds (r : ℕ) (P : ℕ → Prop) (j : ℕ) := ∀ n : ℕ, j^r ≤ n → n < (j+1)^r → P n

lemma block_within {P : ℕ → Prop} (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, Throughout (spanConst r) (1/r) P m →
      BlockHolds r P (pIndex r m) := by
  filter_upwards [(pIndex_limit hr).eventually (eventually_gt_atTop (0:ℕ))]
    with m hj hm n hn hn'
  apply hm n
  let j := pIndex r m
  obtain ⟨hl,hu⟩ := pIndex_span hr m
  have h₁ : (j:ℝ)^r ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ : (n:ℝ) < ((j:ℝ)+1)^r := by exact_mod_cast hn'
  have h₃ : (j:ℝ)^r ≤ (m:ℝ) := by exact_mod_cast hl
  have h₄ : (m:ℝ) < ((j:ℝ)+1)^r := by exact_mod_cast hu
  have hb : |(n:ℝ)-m| ≤ ((j:ℝ)+1)^r-(j:ℝ)^r := by
    rw [abs_le]
    constructor <;> linarith
  exact hb.trans ((width_bound r hj).trans (mul_le_mul_of_nonneg_left (power_span hr hl)
    (by unfold spanConst; positivity)))

theorem power_intervals (hr : 0 < r)
    (he : ∀ b : ℕ, ∀ [NeZero b], b ∈ B → RightFree b)
    (h : Signals B) (hz : z ∈ entries B) (s : Bool) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A : ℝ, 0 ≤ A →
      Thick (BlockHolds r (Dominates B z s A D)) := by
  obtain ⟨D,hD,hd⟩ := whole_intervals (C:=spanConst r) (by unfold spanConst; positivity)
    (inv_range hr).1 (inv_range hr).2 he h hz s
  exact ⟨D,hD,fun A ha => count_blocks hr (hd A ha) (block_within hr)⟩


end

end Steps.Slope.Race
