import Steps.SieveAll

/-! Exponent of distribution 145003/195004, with no condition on the factorization of the modulus. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}

theorem level (hα : α < 145003/195004) :
    ∃ η : ℝ, 0 < η ∧ ∃ K : ℝ, 0 < K ∧
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (X:ℝ)^α →
      ∀ a : ℕ, 0 < a → a ≤ b → a.Coprime b →
        |(below X a b:ℝ)-((X:ℝ)/b)*density b| ≤ K*((X:ℝ)^(1-η)/b) := by
  refine ⟨exponent,exponent_pos,constant,constant_pos,?_⟩
  filter_upwards [all_classes hα] with X hh
  intro b hp hb a _ _ hc
  have he := hh b hp hb a (by rw [hc.gcd_eq_one];exact squarefree_one)
  simpa [hc.gcd_eq_one,commonDensity,(factor_mul b).map_one] using he

end

end Steps.Sieve
