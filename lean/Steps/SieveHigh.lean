import Steps.SieveWide

/-! The corresponding estimate with the mean over reduced classes. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section
open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}

theorem long_centered (hα : α < 679/913) :
    ∃ η : ℝ, 0 < η ∧ ∃ K : ℝ, 0 < K ∧
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (X:ℝ)^α →
      ∀ a : ℕ, a.Coprime b →
        |(below X a b:ℝ)-average X b| ≤ K*((X:ℝ)^(1-η)/b) := by
  obtain ⟨η,hη,C,hC,he⟩ := long_classes hα
  refine ⟨η,hη,2*C,by positivity,?_⟩
  filter_upwards [he] with X h
  intro b hb hl a hc
  have hu (r : ℕ) (hr : r.Coprime b) :
      |(below X r b:ℝ)-((X:ℝ)/b)*density b| ≤ C*((X:ℝ)^(1-η)/b) := by
    have he := h b hb hl r (by rw [hr.gcd_eq_one];exact squarefree_one)
    simpa [hr.gcd_eq_one,commonDensity,(factor_mul b).map_one] using he
  have hm := mean_error (X:=X) hb (fun i hi => hu i (Slope.mem_units.mp hi).2.2)
  refine (abs_sub_le _ ((X:ℝ)/b*density b) _).trans ?_
  rw [abs_sub_comm _ (average X b)]
  exact (add_le_add (hu a hc) hm).trans_eq (by ring)

end

end Steps.Sieve
