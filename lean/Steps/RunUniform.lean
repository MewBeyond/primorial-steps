import Steps.RunSelect
import Steps.RunRep
import Steps.StepMargin
import Steps.LcmRace

/-! One exceptional set works for the whole finite family, for every displacement. -/

namespace Steps.Slope.Race

open Filter Topology Finset Steps.Inverse Steps.Contour Steps.Sampling
open scoped Classical BigOperators

noncomputable section

variable {B : Finset ℕ} {C γ : ℝ}

def Varies (B : Finset ℕ) (C γ K : ℝ) (m : ℕ) :=
  ∀ i ∈ entries B, ∀ n, CloseTo C γ m n →
    |deviation i n-deviation i m| ≤ K*Real.sqrt m

theorem all_variations (hc : 0 ≤ C) (hp : 0 < γ) (hu : γ ≤ 1)
    (he : Steps.Inverse.edge (B : Set ℕ) = 1/2) :
    ∃ K : ℝ, 0 ≤ K ∧ Preserves (Varies B C γ K) := by
  have hw (i : ℕ × ℕ) (hi : i ∈ entries B) := uniform_variation (u:=deviation i) hc
    (γ:=γ) (fun _ hs => half_rep (S:=(B : Set ℕ)) (entered.mp hi).1
      (entered.mp hi).2 hs hp hu he)
  choose! D hd using hw
  have h₁ := fun i hi => (hd i hi).1
  let K := ∑ i ∈ entries B, D i
  refine ⟨K,sum_nonneg h₁,?_⟩
  apply preserve_all (entries B)
  intro i hi
  refine (hd i hi).2.weaken (Eventually.of_forall fun m hm n hn => ?_)
  exact (hm n hn).trans (mul_le_mul_of_nonneg_right (single_le_sum h₁ hi) (by positivity))

lemma nearby_lengths (C : ℝ) (hp : 0 < γ) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, CloseTo C γ m n →
      L ≤ n ∧ Real.sqrt m ≤ 2*Real.sqrt n ∧ Real.sqrt n ≤ 2*Real.sqrt m := by
  filter_upwards [absorb (2*C) (show 1-γ < 1 by linarith),eventually_ge_atTop (2*L)]
    with m hh hm n hn
  rw [Real.rpow_one] at hh
  obtain ⟨hl,hu⟩ := abs_le.mp hn
  have hm' : 2*(L:ℝ) ≤ m := by exact_mod_cast hm
  have hv : (L:ℝ) ≤ n := by linarith
  exact ⟨by exact_mod_cast hv,roots_compare (by linarith),roots_compare (by linarith)⟩


end

end Steps.Slope.Race
