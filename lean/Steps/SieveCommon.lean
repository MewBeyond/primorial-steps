import Steps.SieveFourth
import Steps.SieveCommonCost
import Steps.SieveRange
import Steps.SieveZeta

/-! A relative error bound uniform in the squarefree common divisor. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b H : ℕ} {γ δ : ℝ}
variable {A g : ℕ}

set_option exponentiation.threshold 60000

theorem common_distribution (A : ℕ) (hγ : γ < 913/234) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ m : ℕ in atTop, ∀ a b g : ℕ, 0 < a → 0 < b → a.Coprime b →
      (top m a b:ℝ) ≤ (m:ℝ)^γ → Squarefree g → g ≤ m^A →
      commonError m a b g * g.divisors.card ≤ C*(m:ℝ)^(1-δ) := by
  obtain ⟨L,hL,hk⟩ := scale_for hγ
  have hl : 0 < L := by omega
  refine ⟨gain L/2,half_pos (gain_pos _),(Box.cost L:ℝ)+3,by positivity,?_⟩
  filter_upwards [enough hL,(pIndex_limit hl).eventually (fourth_limit A L)] with m ht hd
  have hr := ht.1
  intro a b g ha hb hc hh hg he
  have hv := hd m hr.2.2.1 g (Nat.pos_of_ne_zero hg.ne_zero) he
  have hz := admissible_height hr hγ hk hh
  have h := common_from_roots hr.pos ht.square ha hc hr.2.2.2
    (broad_top hr.length hr.pos hz) hg ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hv)
    (ht.roots hb hc hz)
  have hm : (0:ℝ) < m := by exact_mod_cast hr.length
  rw [Real.rpow_sub hm,Real.rpow_one,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (fourth_gain hr hv) (abs_nonneg _)).trans h

lemma density_floor (b : ℕ) {g : ℕ} (hg : Squarefree g) :
    6/Real.pi^2 ≤ commonDensity b g * g.divisors.card := by
  rw [commonDensity,mul_assoc,mul_comm (factor b g)]
  exact (mul_one (6/Real.pi^2)).symm.le.trans (mul_le_mul (density_lower _)
    (factor_bounds b hg).2.2 zero_le_one (by linarith [(density_bounds (g*b)).1]))

theorem common_floor (A : ℕ) (hγ : γ < 913/234) {ρ : ℝ} (hρ : ρ < 6/Real.pi^2) :
    ∀ᶠ m : ℕ in atTop, ∀ a b g : ℕ, 0 < a → 0 < b → a.Coprime b →
      (top m a b:ℝ) ≤ (m:ℝ)^γ → Squarefree g → g ≤ m^A →
      ρ*m ≤ (number m (g*a) (g*b):ℝ) * g.divisors.card := by
  obtain ⟨δ,hδ,C,hC,he⟩ := common_distribution A hγ
  have hd := sub_pos.mpr hρ
  filter_upwards [he,eventually_gt_atTop 0,(go_up hδ).eventually
    (eventually_ge_atTop (C/(6/Real.pi^2-ρ)))] with m hm hp h'
  intro a b g ha hb hc hh hg hu
  have hv := hm a b g ha hb hc hh hg hu
  have ht : (0:ℝ) < m := by exact_mod_cast hp
  have hy : C*(m:ℝ)^(1-δ) ≤ (6/Real.pi^2-ρ)*m := by
    rw [Real.rpow_sub ht,Real.rpow_one,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h') ht.le).trans_eq (by ring)
  unfold commonError at hv
  have hl := mul_le_mul_of_nonneg_left (density_floor b hg) ht.le
  have hx := mul_le_mul_of_nonneg_right (neg_le_abs
    ((number m (g*a) (g*b):ℝ) - (m:ℝ)*commonDensity b g))
    (Nat.cast_nonneg (α:=ℝ) g.divisors.card)
  linarith only [hx,hl,hv.trans hy]

theorem common_fraction (A : ℕ) (hγ : γ < 913/234) :
    ∀ᶠ m : ℕ in atTop, ∀ a b g : ℕ, 0 < a → 0 < b → a.Coprime b →
      (top m a b:ℝ) ≤ (m:ℝ)^γ → Squarefree g → g ≤ m^A →
      m ≤ 2 * number m (g*a) (g*b) * g.divisors.card := by
  filter_upwards [common_floor A hγ half_basel] with m h
  intro a b g ha hb hc hh hg hu
  have ht : (m:ℝ) ≤ 2 * number m (g*a) (g*b) * (g.divisors.card:ℝ) := by
    linarith only [h a b g ha hb hc hh hg hu]
  exact_mod_cast ht

end

end Steps.Sieve
