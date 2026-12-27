import Steps.RootTransfer
import Steps.SparseSteps

/-! The two directions of the sparse one-sided criterion. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope

variable {τ : Line}

lemma root_difference {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) {b : ℕ} (hb : 0 < b)
    (h : EstimateAt τ b) {α : ℝ} (hα : τ.val < α) :
    ∀ᶠ n : ℕ in atTop, ‖difference κ b n‖ ≤ (b : ℝ)^α * (n : ℝ)^α + 1 := by
  filter_upwards [score_as_cost hb (root_law h),root_cost hb h hα] with n hc hh
  obtain ⟨r,hr,he⟩ := hc (κ b n) (hk b n)
  rw [difference,he,Real.norm_eq_abs,← Real.mul_rpow (by positivity) (by positivity)]
  exact hh r hr

theorem forward {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) {b : ℕ} (hb : 0 < b)
    (h : EstimateAt τ b) : Beyond τ (difference κ b) := by
  intro σ hσ
  have ht := τ.property.1
  obtain ⟨α,hα,ha⟩ := exists_between hσ
  have ha' : Summable (fun n : ℕ => (n : ℝ)^α * wt σ n) := by
    refine (Real.summable_nat_rpow.mpr (show α + (-σ-1) < -1 by linarith)).congr_atTop ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [wt,Real.rpow_add (by positivity)]
  refine Summable.of_norm_bounded_eventually (((ha'.mul_left ((b : ℝ)^α))).add
    (Real.summable_nat_rpow.mpr (show -σ-1 < -1 by linarith))) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [root_difference hk hb h hα] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (wt_nn _ _))]
  have hu := mul_le_mul_of_nonneg_right hn (wt_nn σ n)
  rwa [add_mul,mul_assoc,one_mul] at hu

lemma forward_low {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) {b : ℕ} (hb : 0 < b)
    (h : EstimateAt τ b) : Beyond τ (loss κ b) := by
  refine (forward hk hb h).bound (Eventually.of_forall fun n => ?_)
  rw [loss,Real.norm_of_nonneg (le_max_left _ _),Real.norm_eq_abs]
  exact max_le (abs_nonneg _) (neg_le_abs _)

def PrimeEstimates := ∀ b : ℕ, 0 < b → RootEstimate b

theorem sparse_forward {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) (h : PrimeEstimates) :
    Sparse κ := by
  intro q hq
  refine ⟨2*q,by omega,dvd_mul_left q _,fun N => ⟨N,le_rfl,?_⟩⟩
  exact forward_low hk (by positivity) (h _ (by positivity))

theorem prime_estimates (h : DirichletStrip) : PrimeEstimates := by
  intro q hq
  haveI : NeZero q := ⟨hq.ne'⟩
  exact Steps.Contour.right_prime_estimate (h q)

theorem sparse_equivalence {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) :
    Sparse κ ↔ DirichletStrip :=
  ⟨sparse_converse hk,fun h => sparse_forward hk (prime_estimates h)⟩

theorem single_modulus {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) (ht : Tests κ q) : RootEstimate q :=
  Steps.Contour.right_prime_estimate (sparse_level hk hq ht)

end

end Steps.Inverse
