import Steps.SieveRange
import Steps.UnitNumber

/-! Move to the positive representative without changing the gcd. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b g X : ℕ} {α β γ δ : ℝ}

lemma residue_rep (hb : 0 < b) (a : ℕ) : ∃ r, 0 < r ∧ r ≤ b ∧ r ≡ a [MOD b] := by
  obtain ⟨r,hp,hl,_,he⟩ := Slope.positive_rep hb (by omega : 0 < a+b)
  exact ⟨r,hp,hl,he.trans (by show (a+b)%b=a%b; simp)⟩

lemma necessary {n : ℕ} (h : n ≡ a [MOD b]) (hn : Squarefree n) : Squarefree (a.gcd b) := by
  rw [← h.gcd_eq]
  exact hn.squarefree_of_dvd (Nat.gcd_dvd_left _ _)

lemma same_below (X : ℕ) {r : ℕ} (he : r ≡ a [MOD b]) : below X r b = below X a b := by
  unfold below belowSet
  congr 1
  ext n
  simp only [mem_filter]
  exact and_congr Iff.rfl (and_congr
    ⟨fun h => h.trans he,fun h => h.trans he.symm⟩ Iff.rfl)

end

end Steps.Sieve
