import Steps.SieveWhole
import Steps.SieveHigh
import Steps.SieveZeta

/-! Exact admissibility criterion for every residue, including zero. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}


lemma relative (hα : α < 679/913) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (X:ℝ)^α →
      ∀ a : ℕ, Squarefree (a.gcd b) →
        |(below X a b:ℝ)-((X:ℝ)/b)*commonDensity (b/a.gcd b) (a.gcd b)| *
          (a.gcd b).divisors.card ≤ ε*((X:ℝ)/b) := by
  obtain ⟨η,hη,K,_,he⟩ := long_classes hα
  filter_upwards [he,eventually_gt_atTop 0,(go_up hη).eventually
    (eventually_ge_atTop (K/ε))] with X h hx hh
  intro b hp hb a ha
  have ht : (0:ℝ) < X := by exact_mod_cast hx
  refine (h b hp hb a ha).trans ?_
  rw [Real.rpow_sub ht,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hh)
    (show 0 ≤ ((X:ℝ)/(X:ℝ)^η)/b by positivity)).trans_eq
    (by have hp' : (0:ℝ) < b := by exact_mod_cast hp
        field_simp)

theorem below_fraction (hα : α < 679/913) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (X:ℝ)^α →
      ∀ a : ℕ, Squarefree (a.gcd b) → X ≤ 2 * b * below X a b * (a.gcd b).divisors.card := by
  filter_upwards [relative hα (sub_pos.mpr half_basel)] with X hh
  intro b hp hb a ha
  have hv := hh b hp hb a ha
  let g := a.gcd b
  have hl := mul_le_mul_of_nonneg_left (density_floor (b/g) ha)
    (by positivity : (0:ℝ) ≤ (X:ℝ)/b)
  have hx := mul_le_mul_of_nonneg_right (neg_le_abs
    ((below X a b:ℝ)-(X:ℝ)/b*commonDensity (b/g) g))
    (Nat.cast_nonneg (α:=ℝ) g.divisors.card)
  have hz : (X:ℝ)/b ≤ 2*below X a b*(g.divisors.card:ℝ) := by
    linarith only [hl,hx,hv]
  have he : (X:ℝ) ≤ 2*b*below X a b*(g.divisors.card:ℝ) :=
    ((div_le_iff₀ (by positivity : (0:ℝ)<b)).mp hz).trans_eq (by ring)
  exact_mod_cast he

theorem admissible (hα : α < 679/913) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (X:ℝ)^α →
      ∀ a : ℕ, (∃ n : ℕ, 0 < n ∧ n ≤ X ∧ n ≡ a [MOD b] ∧ Squarefree n) ↔
        Squarefree (a.gcd b) := by
  filter_upwards [eventually_gt_atTop 0,below_fraction hα] with X hX hh
  intro b hp hb a
  constructor
  · rintro ⟨_,_,_,he,hn⟩
    exact necessary he hn
  intro ha
  have hz : 0 < below X a b := by
    by_contra! hn
    have h := hh b hp hb a ha
    simp [Nat.eq_zero_of_le_zero hn] at h
    omega
  obtain ⟨n,hn⟩ := card_pos.mp (show 0 < (belowSet X a b).card from hz)
  obtain ⟨hn,h,hf⟩ := mem_filter.mp hn
  exact ⟨n,(mem_Icc.mp hn).1,(mem_Icc.mp hn).2,h,hf⟩


end

end Steps.Sieve
