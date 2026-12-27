import Steps.SieveHeight
import Steps.Runs
import Steps.Threshold

/-! The entire first window in the extended height range, uniformly in the order. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m n k a b g u d q K : ℕ} {γ : ℝ}

set_option exponentiation.threshold 4096

def Admitted (γ : ℝ) (k m d : ℕ) :=
  0 < d ∧ ∃ u : ℕ, 0 < u ∧ Progression k m u d ∧ Low γ m u d

theorem extended_first (hl : 2 ≤ γ) (hγ : γ < 913/234) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≥ 2, ∀ n ≥ m, ∀ u d : ℕ, 0 < u → 0 < d →
      d ≤ window m ^ k →
      (Progression k n u d ∧ Low γ n u d ↔ Progression k n u d ∧ ReducedCap n u d) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (height_reduction 4 hl hγ)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 64] with m h₁ h₂
  intro k hk n hn u d hu hd hw
  exact hM n (h₁.trans hn) k hk u d hu hd
    (hw.trans (Nat.pow_le_pow_left ((window_mono hn).trans (window_upper (h₂.trans hn))) k))

theorem extended_runs (hl : 2 ≤ γ) (hγ : γ < 913/234) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≥ 2, ∀ n ≥ m, ∀ u d q : ℕ, 0 < u → 0 < d →
      d ≤ window m ^ k → Missing d q →
      (Progression k n u d ∧ Low γ n u d ↔
        Full k d ∧ ∃ a : ℕ, 0 < a ∧ u = a*d ∧ a+n ≤ q) := by
  filter_upwards [extended_first hl hγ,eventually_ge_atTop 4] with m hh hm
  intro k hk n hn u d q hu hd hw hq
  exact (hh k hk n hn u d hu hd hw).trans (low_runs hk hm hn hu hd hw hq)

theorem extended_minimum (hl : 2 ≤ γ) (hγ : γ < 913/234) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≥ 2,
      IsLeast {d : ℕ | Admitted γ k m d} (primorial m ^ k) := by
  filter_upwards [extended_first hl hγ,eventually_ge_atTop 4] with m hh hm
  intro k hk
  obtain ⟨⟨hd,u,hu,hf,ht⟩,he⟩ := low_minimum hk hm
  refine ⟨⟨hd,u,hu,hf,from_low (by omega) hl ht⟩,?_⟩
  rintro d ⟨hd,u,hu,hf,ht⟩
  rcases le_or_gt d (window m ^ k) with hw|hw
  · exact he (show LowFits k m d from
      ⟨hd,u,hu,(hh k hk m le_rfl u d hu hd hw).mp ⟨hf,ht⟩⟩)
  exact (window_start m k).trans hw.le


end

end Steps.Sieve
