import Steps.SieveCurve
import Steps.SieveFourth
import Steps.SieveRange

/-! Power savings on an initial progression and in the presence of an arbitrary squarefree factor. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b g X : ℕ} {α β γ δ : ℝ}

set_option exponentiation.threshold 60000

theorem first_distribution :
    ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, 0 < a → a ≤ b → a.Coprime b →
      (b:ℝ) ≤ (m:ℝ)^(145003/50001:ℝ) →
      error m a b ≤ ((Box.cost 50000:ℝ)+3)*(m:ℝ)^(1-gain 50000) := by
  filter_upwards [prepared (by decide : 0 < 50000)] with m hp
  intro a b ha hb hc hh
  have hr := hp.1
  obtain ⟨ht,he⟩ := hp.bound le_rfl hb (ha.trans_le hb) hc (initial_step hr hh)
  have h := from_roots hr.pos (hr.lower (by decide)) ha hc hr.2.2.2 ht he
  have hm : (0:ℝ) < m := by exact_mod_cast hr.length
  rw [Real.rpow_sub hm,Real.rpow_one,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left (root_gain hr) (abs_nonneg _)).trans h

theorem first_common (A : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ a b g : ℕ, 0 < a → a ≤ b → a.Coprime b →
      (b:ℝ) ≤ (m:ℝ)^(145003/50001:ℝ) → Squarefree g → g ≤ m^A →
      commonError m a b g * g.divisors.card ≤
        ((Box.cost 50000:ℝ)+3)*(m:ℝ)^(1-gain 50000/2) := by
  have hl : 0 < 50000 := by decide
  filter_upwards [prepared hl,(pIndex_limit hl).eventually (fourth_limit A 50000)] with m hp hd
  intro a b g ha hb hc hh hg he
  have hr := hp.1
  obtain ⟨ht,hx⟩ := hp.bound le_rfl hb (ha.trans_le hb) hc (initial_step hr hh)
  have hv := hd m hr.2.2.1 g (Nat.pos_of_ne_zero hg.ne_zero) he
  have h := common_from_roots hr.pos (hr.lower (by decide)) ha hc hr.2.2.2 ht hg
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hv) hx
  have hm : (0:ℝ) < m := by exact_mod_cast hr.length
  rw [Real.rpow_sub hm,Real.rpow_one,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (fourth_gain hr hv) (abs_nonneg _)).trans h


end

end Steps.Sieve
