import Steps.Forward

/-! Growth and comparison of the one-sided and absolute errors. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope Steps.Contour

lemma score_nonneg {b k m : ℕ} (hb : 0 < b) (hm : 4*(b+1) ≤ m) (hk : 2 ≤ k) :
    0 ≤ normalized b m k := by
  obtain ⟨a,c,g,_,_,hc,_,hg,he,_⟩ := (exact_minimum hb hm hk).1
  have hcb : c = b := hc
  subst c
  have hh : (b:ℝ) ≤ (leastStep b m k:ℝ) := by
    rw [he]
    exact_mod_cast Nat.le_mul_of_pos_left b hg
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) hh)) (by positivity)

lemma amount_bound (b r n : ℕ) :
    amount b r n ≤ phi b * Real.log 4 * n := by
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [amount,mul_assoc,phi,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => ?_
  have hh : piece b r j n ≤ psi (n/j) := by
    unfold piece psi
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    exact ArithmeticFunction.vonMangoldt_nonneg
  exact (hh.trans (psi_bounds _).2).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.div_le_self n j)) hlog)

variable {κ : ℕ → ℕ → ℕ} {b : ℕ}

lemma linear_difference (hk : OrderOK κ) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, |difference κ b m| ≤ (phi b * Real.log 4 * b + rate b) * m := by
  filter_upwards [eventually_ge_atTop (4*(b+1))] with m hm
  have h0 := score_nonneg hb hm (hk b m)
  have h1 := (score_le (one_unit hb) hm (hk b m) le_rfl).trans (amount_bound b 1 (b*m))
  rw [Nat.cast_mul] at h1
  have h2 := mul_nonneg (rate_pos hb).le (Nat.cast_nonneg (α:=ℝ) m)
  rw [difference]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma power_difference (hk : OrderOK κ) (hb : 0 < b) {σ : ℝ} (hs : 1 < σ) :
    ∀ᶠ m : ℕ in atTop, |difference κ b m| ≤ (m:ℝ)^σ := by
  filter_upwards [linear_difference hk hb,absorb (phi b * Real.log 4 * b + rate b) hs]
    with m ht hm
  rw [Real.rpow_one] at hm
  exact ht.trans hm

lemma subpower_difference (hk : OrderOK κ) (hb : 0 < b)
    {τ : Line} (h : EstimateAt τ b) {σ : ℝ} (hs : τ.val < σ) :
    ∀ᶠ m : ℕ in atTop, |difference κ b m| ≤ (m:ℝ)^σ := by
  obtain ⟨α,hl,hu⟩ := exists_between hs
  filter_upwards [root_difference hk hb h hl,absorb ((b:ℝ)^α+1) hu,
    eventually_ge_atTop (1:ℕ)] with m hm he hn
  rw [add_mul,one_mul] at he
  rw [Real.norm_eq_abs] at hm
  exact hm.trans ((add_le_add le_rfl (Real.one_le_rpow (by exact_mod_cast hn)
    (by linarith [τ.property.1]))).trans he)

def BetweenErrors (κ : ℕ → ℕ → ℕ) (b : ℕ) (E : ℕ → ℝ) :=
  ∀ᶠ m : ℕ in atTop, loss κ b m ≤ |E m| ∧ |E m| ≤ |difference κ b m|

lemma between_loss (κ : ℕ → ℕ → ℕ) (b : ℕ) : BetweenErrors κ b (loss κ b) := by
  refine Eventually.of_forall fun m => ⟨le_abs_self _,?_⟩
  rw [loss,abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (neg_le_abs _)

lemma between_difference (κ : ℕ → ℕ → ℕ) (b : ℕ) : BetweenErrors κ b (difference κ b) :=
  Eventually.of_forall fun _ => ⟨max_le (abs_nonneg _) (neg_le_abs _),le_rfl⟩

end

end Steps.Inverse
