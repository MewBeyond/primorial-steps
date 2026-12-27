import Steps.MeshSection
import Steps.MeshDiagonal

/-! Critical indices with respect to a sparse observation counter. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling


def rescaled (r : ℕ) (T : Set ℝ) : Set ℝ := {t | 1/2 ≤ t ∧ (r:ℝ)*t ∈ T}

variable {r b : ℕ} {T : Set ℝ} {E : ℕ → ℝ} {a : ℕ → ℕ} {κ : ℕ → ℕ → ℕ}

lemma Gauge.rescale (h : Gauge E T) (hr : 0 < r) :
    Gauge (fun m => E (pIndex r m)) (rescaled r T) := by
  have hp : 0 < (r:ℝ) := by positivity
  constructor
  · rintro t ⟨ht,hh⟩
    refine ⟨ht,fun σ hs => ?_⟩
    exact index_sum hr (by linarith) ((h.1 _ hh).2 _ (mul_lt_mul_of_pos_left hs hp))
  intro t ht hh σ hs
  refine ⟨ht.trans hs.le,h.2 (r*t) ?_ ?_ _ (mul_lt_mul_of_pos_left hs hp)⟩
  · exact ht.trans (le_mul_of_one_le_left (by linarith) (by exact_mod_cast hr))
  filter_upwards [(power_limit hr).eventually hh] with j hj
  rw [pIndex_pow hr,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _)] at hj
  exact hj

theorem sampled_blocks (hr : 0 < r) (ha : Picks r a) (hk : OrderOK κ)
    (ho : Observes κ b a E) (hg : Gauge E T) :
    SampleTest (1/(r:ℝ)) b (rescaled r T) := by
  refine ⟨κ,fun m => a (pIndex r m),fun m => E (pIndex r m),hk,
    ha.moves hr,?_,hg.rescale hr⟩
  exact (pIndex_limit hr).eventually ho


end

end Steps.Inverse
