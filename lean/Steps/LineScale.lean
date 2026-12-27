import Steps.LineBudget

/-! Critical sets, allowing a different power at each length. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
def Fits (κ : ℕ → ℕ → ℕ) (b : ℕ) (T : Set ℝ) :=
  (∀ t ∈ T, 1/2 ≤ t ∧ ∀ τ : Line, τ.val = t → Beyond τ (loss κ b)) ∧
  ∀ t : ℝ, 1/2 ≤ t → (∀ᶠ m : ℕ in atTop, |difference κ b m| ≤ (m : ℝ)^t) →
    ∀ σ, t < σ → σ ∈ T

def pointSet (E : ℕ → ℝ) : Set ℝ :=
  {t | 1/2 ≤ t ∧ ∀ᶠ m : ℕ in atTop, |E m| ≤ (m : ℝ)^t}

def scaled (E : ℕ → ℝ) (t : ℝ) (n : ℕ) := |E n| / (n : ℝ)^t

def powerSet (p E : ℕ → ℝ) : Set ℝ :=
  {t | 1/2 ≤ t ∧ Summable fun n : ℕ => scaled E t n ^ p n / (n : ℝ)}

variable {κ : ℕ → ℕ → ℕ} {b : ℕ} {E : ℕ → ℝ} {t σ : ℝ}

lemma weight_split (E : ℕ → ℝ) (t σ : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖E n‖ * wt σ n = scaled E t n * (n:ℝ)^(t-σ-1) := by
  rw [Real.norm_eq_abs,scaled,wt,show t-σ-1=t+(-σ-1) by ring,
    Real.rpow_add (by positivity)]
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma scaled_le {n : ℕ} (hn : 0 < n) (he : |E n| ≤ (n : ℝ)^t) :
    scaled E σ n ≤ (n:ℝ)^(t-σ) := by
  rw [scaled,Real.rpow_sub (by positivity)]
  exact div_le_div_of_nonneg_right he (by positivity)

lemma power_tail (ht : ∀ᶠ m : ℕ in atTop, |E m| ≤ (m:ℝ)^t) (hs : t < σ) :
    Summable fun m => ‖E m‖ * wt σ m := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_nat_rpow.mpr (show t-σ-1 < -1 by linarith)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht,eventually_gt_atTop (0 : ℕ)] with n he hn
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (wt_nn _ _)),Real.norm_eq_abs,
    wt,show t-σ-1=t+(-σ-1) by ring,Real.rpow_add (by positivity)]
  exact mul_le_mul_of_nonneg_right he (by positivity)

lemma points_fit (he : BetweenErrors κ b E) : Fits κ b (pointSet E) := by
  constructor
  · rintro t ⟨ht,hh⟩
    refine ⟨ht,fun τ heq => ?_⟩
    subst t
    refine Beyond.bound (g:=E) (fun _ hs => power_tail hh hs) ?_
    filter_upwards [he] with n hn
    rw [Real.norm_of_nonneg (show 0 ≤ loss κ b n from le_max_left _ _),Real.norm_eq_abs]
    exact hn.1
  · intro t ht hh σ hs
    refine ⟨ht.trans hs.le,?_⟩
    filter_upwards [hh,he,eventually_ge_atTop (1 : ℕ)] with n hn he' h1
    exact he'.2.trans (hn.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast h1) hs.le))

end

end Steps.Inverse
