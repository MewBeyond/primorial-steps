import Steps.FixedWinner
import Steps.DistinctRates

/-! One modulus for an arbitrary constraint. For large lengths, one
    residue in that modulus works at every order simultaneously. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

open Filter

lemma rate_height {b : ℕ} (hb : 0 < b) : Real.log ((b:ℝ)+1) ≤ rate b := by
  have h := mean_bound hb (one_dvd b)
  rw [mean_one hb] at h
  exact (harm_logs hb).2.2.trans h

theorem one_best {A : Set ℕ} (hA : ∃ b : ℕ, 0 < b ∧ b ∈ A) :
    ∃! b : ℕ, best A b := by
  obtain ⟨v,ρ,ε,hp⟩ := exists_plan hA
  obtain ⟨_,he,hc,⟨b,hb⟩,hh⟩ := hp
  obtain ⟨hu,hr⟩ := leader_mem.mp hb
  obtain ⟨_,hl,hm⟩ := candidate.mp hu
  have hg : best A b := by
    refine ⟨hl,hm,?_⟩
    intro u hs hu
    rw [hr]
    by_cases hv : u < 4^v
    · rcases hh u (candidate.mpr ⟨hv,hu,hs⟩) with hl | hl
      · exact hl.1.symm.le
      linarith only [hl,he]
    have hx : ceilingRate v ≤ Real.log ((u:ℝ)+1) := by
      have ht : (4:ℝ)^v ≤ u := by exact_mod_cast le_of_not_gt hv
      rw [ceilingRate,← Real.log_pow]
      exact Real.log_le_log (by positivity) (ht.trans (by linarith))
    exact (show ρ ≤ ceilingRate v by linarith only [hc,he]).trans (hx.trans (rate_height hu))
  refine ⟨b,hg,?_⟩
  intro d hd
  exact rate_injective hd.1 hl (le_antisymm (hd.2.2 b hm hl) (hg.2.2 d hd.2.1 hd.1))

namespace Race

theorem universal_winner {A : Set ℕ} (hA : ∃ b : ℕ, 0 < b ∧ b ∈ A)
    (law : ∀ b : ℕ, 0 < b → b ∈ A → Law b) :
    ∃ b : ℕ, best A b ∧
      ∀ᶠ m : ℕ in atTop, ∃! r : ℕ, r ∈ units b ∧ ∀ k ≥ 2, First {b} (b,r) m k ∧
        ∀ wide : Bool, (wide = true → Input) → Wins A (b,r) m k wide := by
  obtain ⟨v,ρ,ε,p,H⟩ := any_set hA law
  obtain ⟨b,he⟩ := only_leader p
  have hb : b ∈ leaders A v ρ := he ▸ mem_singleton_self b
  exact ⟨b,(global_leaders p law b).mp hb,common_winner H
    (fun d hd => law d (candidate.mp hd).2.1 (candidate.mp hd).2.2) he⟩

end Race
end Steps.Slope
