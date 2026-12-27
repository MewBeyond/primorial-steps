import Steps.LawProved
import Steps.FirstChoice
import Steps.UniversalWinner

/-! Elimination of the prime-distribution input for arbitrary sets of reduced differences. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Slope Steps.Slope.Race

theorem classified {A : Set ℕ} (hA : ∃ b : ℕ, 0 < b ∧ b ∈ A) :
    ∃ (b v : ℕ) (ε : ℝ), best A b ∧ Plan A v (rate b) ε ∧
      leaders A v (rate b) = {b} ∧ Classification A v (rate b) ε ∧
      ∀ᶠ m : ℕ in atTop, ∃! r : ℕ, r ∈ units b ∧ ∀ k ≥ 2, First {b} (b,r) m k ∧
        ∀ wide : Bool, (wide = true → Input) → Wins A (b,r) m k wide := by
  have law : ∀ b : ℕ, 0 < b → b ∈ A → Law b := fun _ hb _ => fixed hb
  obtain ⟨v,ρ,ε,p,H⟩ := any_set hA law
  obtain ⟨b,he⟩ := only_leader p
  have hb : b ∈ leaders A v ρ := he ▸ Finset.mem_singleton_self b
  have hr := (leader_mem.mp hb).2
  subst ρ
  exact ⟨b,v,ε,(global_leaders p law b).mp hb,p,he,H,common_winner H
    (fun _ hd => fixed (candidate.mp hd).2.1) he⟩

theorem threshold {t b : ℕ} (ht : 2 ≤ t) (hw : Winner t b) :
    ∃ (v : ℕ) (ρ ε : ℝ), Plan (above t) v ρ ε ∧ Classification (above t) v ρ ε ∧
      leaders (above t) v ρ = {b} ∧ ρ = rate b :=
  selected ht hw (fun _ hb => fixed (by omega))

theorem reversal_pair :
    Classification (above 3) 2 (9/4) (1/12) ∧ leaders (above 3) 2 (9/4) = {3} ∧
    Classification (above 4) 2 (125/48) (1/64) ∧ leaders (above 4) 2 (125/48) = {5} :=
  reversal fun _ hb _ => fixed (by omega)

end

end Steps.PrimeLaw
