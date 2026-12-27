import Steps.SieveCentered
import Steps.SieveWhole

/-! An explicit density, common-divisor estimate and exact power in the centered estimate. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b g : ℕ} {α β : ℝ}

theorem common_exact (hb : 0 < b) (hg : Squarefree g) :
    commonDensity b g =
      (6/Real.pi^2 / ∏ p ∈ (g*b).primeFactors, (1-1/(p:ℝ)^2)) *
      ∏ p ∈ g.primeFactors.filter (fun p => ¬p ∣ b), (1-1/(p:ℝ)) := by
  rw [commonDensity,density_exact (Nat.mul_ne_zero hg.ne_zero hb.ne'),factor_decomp b hg,
    prod_filter]
  congr 1
  refine prod_congr rfl ?_
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  simp only [factor_prime b h,h.coprime_iff_not_dvd]

theorem long_common (hβ : 234/913 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ m : ℕ in atTop, ∀ a b g : ℕ, 0 < a → 0 < b → a.Coprime b →
        ((g:ℝ)*top m a b)^β ≤ m → Squarefree g →
        commonError m a b g * g.divisors.card ≤ C*(m:ℝ)^(1-δ) := by
  have hp : 0 < β := by linarith
  have hγ : β⁻¹ < 913/234 := by rw [← one_div,div_lt_iff₀ hp];linarith
  obtain ⟨δ,hd,C,hC,h⟩ := common_distribution 4 hγ
  refine ⟨δ,hd,C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with m hm hm'
  intro a b g ha hb hc hh hg
  have hz : 1 ≤ g := Nat.pos_of_ne_zero hg.ne_zero
  have hv : (g:ℝ)*top m a b ≤ (m:ℝ)^β⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hp).mpr hh
  have hu : 1 ≤ top m a b := le_trans ha (Nat.le_add_right _ _)
  refine hm a b g ha hb hc (le_trans ?_ hv) hg ?_
  · exact_mod_cast Nat.le_mul_of_pos_left (top m a b) hz
  have ht := hv.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm')
    (show β⁻¹ ≤ (4:ℕ) by push_cast;linarith))
  rw [Real.rpow_natCast] at ht
  exact (Nat.le_mul_of_pos_right g hu).trans (by exact_mod_cast ht)

theorem centered_exact (hα : α < 145003/195004) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (X:ℝ)^α →
      ∀ a : ℕ, a.Coprime b →
        |(below X a b:ℝ)-average X b| ≤ 2*constant*((X:ℝ)^(1-exponent)/b) := by
  filter_upwards [all_classes hα] with X h
  intro b hb hl a hc
  have hu (r : ℕ) (hr : r.Coprime b) :
      |(below X r b:ℝ)-((X:ℝ)/b)*density b| ≤ constant*((X:ℝ)^(1-exponent)/b) := by
    have he := h b hb hl r (by rw [hr.gcd_eq_one];exact squarefree_one)
    simpa [hr.gcd_eq_one,commonDensity,(factor_mul b).map_one] using he
  have hm := mean_error (X:=X) hb (fun i hi => hu i (Slope.mem_units.mp hi).2.2)
  refine (abs_sub_le _ ((X:ℝ)/b*density b) _).trans ?_
  rw [abs_sub_comm _ (average X b)]
  exact (add_le_add (hu a hc) hm).trans_eq (by ring)


end

end Steps.Sieve
