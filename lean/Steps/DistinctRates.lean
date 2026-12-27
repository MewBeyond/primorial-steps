import Steps.UpperPrimes
import Steps.FirstChoice

/-! Distinct steps give distinct leading constants, without any
    hypotheses on primes in short intervals. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2200000 in
lemma short_separation : ∀ b ∈ range 18, ∀ a ∈ range b, 0 < a →
    (a*b.totient)*cleared b a ≠ (b*a.totient)*cleared b b := by
  decide +kernel

lemma congruent_product {s : Finset ℕ} {u v : ℕ} (hp : ∀ p ∈ s, p.Prime)
    (hm : ∀ p ∈ s, u ≡ v [MOD p]) : u ≡ v [MOD ∏ p ∈ s,p] := by
  rcases le_total u v with h|h
  · exact (Nat.modEq_iff_dvd' h).mpr (prod_primes_dvd _ (fun _ h => (hp _ h).prime)
      (fun p he => (Nat.modEq_iff_dvd' h).mp (hm p he)))
  exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' h).mpr
    (prod_primes_dvd _ (fun _ h => (hp _ h).prime)
      (fun p he => (Nat.modEq_iff_dvd' h).mp (hm p he).symm)))

theorem rate_separation {a b : ℕ} (ha : 0 < a) (hab : a < b) : rate a ≠ rate b := by
  intro he
  by_cases h : b < 18
  · exact short_separation b (mem_range.mpr h) a (mem_range.mpr hab) ha
      (cleared_equal ha hab he)
  obtain ⟨s,hs,hb⟩ := enough_all (le_of_not_gt h)
  have hm := congruent_product (u := a*b.totient) (v := b*a.totient) (s := s)
    (fun p h => (hs p h).1) (fun p h =>
      rate_mod ha hab he (hs p h).1 (hs p h).2.1 (hs p h).2.2)
  rw [sq] at hb
  have hx := hm.eq_of_lt_of_lt
    ((Nat.mul_le_mul hab.le (totient_le b)).trans_lt hb)
    ((Nat.mul_le_mul_left b ((totient_le a).trans hab.le)).trans_lt hb)
  exact (equal_cross_excluded ha hab hx).ne he

theorem rate_injective {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : rate a = rate b) :
    a = b :=
  le_antisymm (le_of_not_gt fun hh => rate_separation hb hh h.symm)
    (le_of_not_gt fun hh => rate_separation ha hh h)

theorem only_leader {A : Set ℕ} {v : ℕ} {ρ ε : ℝ} (plan : Plan A v ρ ε) :
    ∃ b : ℕ, leaders A v ρ = {b} := by
  obtain ⟨b,hb⟩ := plan.2.2.2.1
  refine ⟨b,?_⟩
  ext a
  rw [mem_singleton]
  constructor
  · intro ha
    exact rate_injective (candidate.mp (leader_mem.mp ha).1).2.1
      (candidate.mp (leader_mem.mp hb).1).2.1
      ((leader_mem.mp ha).2.trans (leader_mem.mp hb).2.symm)
  rintro rfl
  exact hb

end Steps.Slope
