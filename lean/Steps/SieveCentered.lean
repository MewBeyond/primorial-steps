import Steps.SieveMean

/-! The conventional discrepancy with respect to the mean over reduced residue classes. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}

theorem level_centered (hα : α < 145003/195004) :
    ∃ η : ℝ, 0 < η ∧ ∃ K : ℝ, 0 < K ∧
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (X:ℝ)^α →
      ∀ a : ℕ, 0 < a → a ≤ b → a.Coprime b →
        |(below X a b:ℝ)-average X b| ≤ K*((X:ℝ)^(1-η)/b) := by
  obtain ⟨η,hη,K,hK,he⟩ := level hα
  refine ⟨η,hη,2*K,by positivity,?_⟩
  filter_upwards [he] with X h
  intro b hb hl a ha hx hc
  have hu := h b hb hl
  have hm := mean_error (X:=X) hb (fun i hi => hu i (Slope.mem_units.mp hi).1
    (Slope.mem_units.mp hi).2.1 (Slope.mem_units.mp hi).2.2)
  refine (abs_sub_le _ ((X:ℝ)/b*density b) _).trans ?_
  rw [abs_sub_comm _ (average X b)]
  exact (add_le_add (hu a ha hx hc) hm).trans_eq (by ring)


end

end Steps.Sieve
