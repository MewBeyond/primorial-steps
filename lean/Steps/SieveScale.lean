import Steps.SieveFinal
import Steps.MeshIndex

/-! A fixed integer root scale supplies the divisor bound uniformly in the start and the step. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling

variable {m N a b d n R : ℕ}

set_option exponentiation.threshold 1024

def Ready (L m N : ℕ) := Nat.factorial 10 ≤ N ∧ N^L ≤ m ∧ m ≤ N^(L+1) ∧ Box.Rate m N

lemma ready {L : ℕ} (hL : 0 < L) : ∀ᶠ m : ℕ in atTop, Ready L m (pIndex L m) := by
  have ht := pIndex_limit hL
  filter_upwards [ht.eventually (eventually_ge_atTop (Nat.factorial 10)),
    ht.eventually (eventually_ge_atTop (2^L)),ht.eventually (Box.rate_limit L)] with m h₁ h₂ h₃
  let N := pIndex L m
  have hn : 0 < N := lt_of_lt_of_le (by decide) h₁
  obtain ⟨hl,hh⟩ := pIndex_span hL m
  have hu : m ≤ N^(L+1) := by
    calc
      _ ≤ (N+1)^L := hh.le
      _ ≤ (2*N)^L := Nat.pow_le_pow_left (by omega) _
      _ = 2^L*N^L := mul_pow _ _ _
      _ ≤ N*N^L := Nat.mul_le_mul_right _ h₂
      _ = _ := (pow_succ' _ _).symm
  exact ⟨h₁,hl,hu,h₃ m hu⟩

lemma Ready.lower {L k : ℕ} (h : Ready L m N) (hk : k ≤ L) :
    N^k ≤ m :=
  (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) h.1) hk).trans h.2.1

lemma Ready.pos {L : ℕ} (h : Ready L m N) : 0 < N := lt_of_lt_of_le (by decide) h.1

lemma Ready.length {L : ℕ} (h : Ready L m N) : 0 < m := (Nat.pow_pos h.pos).trans_le h.2.1


end

end Steps.Sieve
