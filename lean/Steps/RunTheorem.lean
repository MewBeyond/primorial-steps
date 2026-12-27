import Steps.RunExtremes

/-! Central lengths of positive lower density give entire intervals of simultaneous wins or losses. -/

namespace Steps.Slope.Race

open Filter Topology Finset Steps.Inverse Steps.Contour Steps.Sampling
open scoped Classical BigOperators

noncomputable section

variable {B : Finset ℕ} {z : ℕ × ℕ} {C γ : ℝ}

def Dominates (B : Finset ℕ) (z : ℕ × ℕ) (s : Bool) (A D : ℝ) (n : ℕ) :=
  Paired B z s A D n ∧ (∀ ρ, Same B ρ → StepMargin B z s A n)

theorem whole_intervals (hc : 0 ≤ C) (hp : 0 < γ) (hu : γ ≤ 1)
    (he : ∀ b : ℕ, ∀ [NeZero b], b ∈ B → RightFree b)
    (h : Signals B) (hz : z ∈ entries B) (s : Bool) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A : ℝ, 0 ≤ A →
      Thick (Throughout C γ (Dominates B z s A D)) := by
  have ht := (edge_iff (B : Set ℕ)).mpr he
  obtain ⟨D,hD,hd⟩ := long_excursions hc hp hu ht h hz s
  let U := ∑ b ∈ B, Real.log (b:ℝ)
  have hU : 0 ≤ U := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  refine ⟨D,hD,fun A ha => (hd (A+U+D) (by positivity)).mono ?_⟩
  filter_upwards [nearby_lengths C hp 1] with m hm hh n hn
  have hy := hh n hn
  exact ⟨hy.lower (by linarith),fun _ hr =>
    upgrade (hm n hn).1 hz (contrast hz hr hy.1)⟩


end

end Steps.Slope.Race
