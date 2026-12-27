import Steps.LineScale

/-! The logarithmic measure works without an upper bound on the exponents. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
variable {κ : ℕ → ℕ → ℕ} {b : ℕ} {E p : ℕ → ℝ} {t σ : ℝ}

lemma low_scale {n : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ p n) (hs : t < σ) :
    ‖E n‖ * wt σ n ≤ (n:ℝ)^(t-σ-1) + scaled E t n ^ p n / (n:ℝ) := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h0 : 0 ≤ scaled E t n := div_nonneg (abs_nonneg _) (by positivity)
  rw [weight_split E t σ hn]
  rcases le_total (scaled E t n) 1 with hlo|hhi
  · exact (mul_le_of_le_one_left (by positivity) hlo).trans
      (le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg h0 _) hp.le))
  have hu : scaled E t n ≤ scaled E t n ^ p n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hhi hx
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [div_eq_mul_inv,← Real.rpow_neg_one]
  exact mul_le_mul hu (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (by positivity) (Real.rpow_nonneg h0 _)

lemma high_scale {n : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ p n) (hs : t < σ)
    (he : |E n| ≤ (n:ℝ)^t) :
    scaled E σ n ^ p n / (n:ℝ) ≤ (n:ℝ)^(t-σ-1) := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h0 : 0 ≤ scaled E σ n := div_nonneg (abs_nonneg _) (by positivity)
  have hu := scaled_le (σ:=σ) hn he
  rw [Real.rpow_sub hp,Real.rpow_one]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (Real.rpow_le_rpow h0 hu (by linarith)).trans ?_
  rw [← Real.rpow_mul hp.le]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by nlinarith)

lemma powers_fit (he : BetweenErrors κ b E) (hp : ∀ᶠ n in atTop, 1 ≤ p n) :
    Fits κ b (powerSet p E) := by
  constructor
  · rintro t ⟨ht,hh⟩
    refine ⟨ht,fun τ heq => ?_⟩
    refine Beyond.bound (g:=E) ?_ ?_
    · intro σ hs
      have hu : t < σ := heq ▸ hs
      refine Summable.of_norm_bounded_eventually
        ((Real.summable_nat_rpow.mpr (show t-σ-1 < -1 by linarith)).add hh) ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hp,eventually_ge_atTop (1 : ℕ)] with n hx hn
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (wt_nn _ _))]
      exact low_scale hn hx hu
    filter_upwards [he] with n hn
    rw [Real.norm_of_nonneg (show 0 ≤ loss κ b n from le_max_left _ _),Real.norm_eq_abs]
    exact hn.1
  · intro t ht hh σ hs
    refine ⟨ht.trans hs.le,Summable.of_norm_bounded_eventually
      (Real.summable_nat_rpow.mpr (show t-σ-1 < -1 by linarith)) ?_⟩
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hp,hh,he,eventually_ge_atTop (1 : ℕ)] with n hx hd hE hn
    have h0 : 0 ≤ scaled E σ n := div_nonneg (abs_nonneg _) (by positivity)
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg h0 _) (Nat.cast_nonneg _))]
    exact high_scale hn hx hs (hE.2.trans hd)

end

end Steps.Inverse
