import Steps.MeshMinimum
import Steps.LineDiagonal

/-! Only two elementary properties of a critical set are needed. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling


def Gauge (E : ℕ → ℝ) (T : Set ℝ) :=
  (∀ t ∈ T, 1/2 ≤ t ∧ ∀ σ : ℝ, t < σ → Summable fun n => ‖E n‖ * wt σ n) ∧
  ∀ t : ℝ, 1/2 ≤ t → (∀ᶠ m : ℕ in atTop, |E m| ≤ (m:ℝ)^t) →
    ∀ σ : ℝ, t < σ → σ ∈ T

variable {E p : ℕ → ℝ}

lemma point_gauge (E : ℕ → ℝ) : Gauge E (pointSet E) := by
  constructor
  · rintro t ⟨ht,hh⟩
    exact ⟨ht, fun _ hs => power_tail hh hs⟩
  intro t ht hh σ hs
  refine ⟨ht.trans hs.le,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℕ)] with n hn hp
  exact hn.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) hs.le)

lemma power_gauge (E : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 1 ≤ p n) :
    Gauge E (powerSet p E) := by
  constructor
  · rintro t ⟨ht,hh⟩
    refine ⟨ht,fun σ hu => ?_⟩
    refine Summable.of_norm_bounded_eventually
      ((Real.summable_nat_rpow.mpr (show t-σ-1 < -1 by linarith)).add hh) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hp,eventually_ge_atTop (1:ℕ)] with n hx hn
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (wt_nn _ _))]
    exact low_scale hn hx hu
  intro t ht hh σ hs
  refine ⟨ht.trans hs.le,Summable.of_norm_bounded_eventually
    (Real.summable_nat_rpow.mpr (show t-σ-1 < -1 by linarith)) ?_⟩
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hp,hh,eventually_ge_atTop (1 : ℕ)] with n hx hd hn
  have h0 : 0 ≤ scaled E σ n := div_nonneg (abs_nonneg _) (by positivity)
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg h0 _) (Nat.cast_nonneg _))]
  exact high_scale hn hx hs hd

def Observes (κ : ℕ → ℕ → ℕ) (b : ℕ) (s : ℕ → ℕ) (E : ℕ → ℝ) :=
  ∀ᶠ i : ℕ in atTop, loss κ b (s i) ≤ |E i| ∧ |E i| ≤ |difference κ b (s i)|

lemma observe_loss (κ : ℕ → ℕ → ℕ) (b : ℕ) (s : ℕ → ℕ) :
    Observes κ b s (fun i => loss κ b (s i)) := by
  refine Eventually.of_forall fun i => ⟨le_abs_self _,?_⟩
  change |loss κ b (s i)| ≤ _
  rw [abs_of_nonneg (show 0 ≤ loss κ b (s i) from le_max_left _ _)]
  exact max_le (abs_nonneg _) (neg_le_abs _)

lemma observe_difference (κ : ℕ → ℕ → ℕ) (b : ℕ) (s : ℕ → ℕ) :
    Observes κ b s (fun i => difference κ b (s i)) :=
  Eventually.of_forall fun _ => ⟨max_le (abs_nonneg _) (neg_le_abs _),le_rfl⟩


end

end Steps.Inverse
