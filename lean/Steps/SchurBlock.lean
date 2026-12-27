import Steps.HighBlocks

/-! Polynomially many primes have a root. Any fixed finite exclusion is allowed. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid

lemma plentiful {S : Finset ℕ} {A n : ℕ} (B : Finset ℕ) (hb : B.card ≤ n)
    (ha : 7*A ≤ n) (ht : n^2 < A*S.card) :
    ∃ s : Finset ℕ, s ⊆ S \ B ∧ s.card = 6*n := by
  have h : 7*n < S.card := by
    by_contra! he
    have h' := Nat.mul_le_mul_left A he
    have h'' := Nat.mul_le_mul_right n ha
    nlinarith only [ht,h',h'']
  have hh := le_card_sdiff B S
  exact exists_subset_card_eq (by omega : 6*n ≤ (S \ B).card)

theorem schur_block {F : ℤ[X]} (hf : 0 < F.natDegree) (B : Finset ℕ) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∃ s : Finset ℕ, s.card = 6*n ∧
      ∀ p ∈ s, p.Prime ∧ p ≤ n^A ∧ p ∉ B ∧ ∃ x : ℤ, (p:ℤ) ∣ F.eval x := by
  obtain ⟨E,hE⟩ := high_interval hf
  obtain ⟨m,hm⟩ := eventually_atTop.1 hE
  refine ⟨2*E,?_⟩
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop B.card,eventually_ge_atTop 2,
    eventually_ge_atTop F.leadingCoeff.natAbs,eventually_ge_atTop (7*(E*F.natDegree))]
    with n hn hb ht hl ha
  have ht' : n ≤ n^2 := Nat.le_pow (by decide)
  obtain ⟨x,hx⟩ := hm _ (hn.trans ht')
  have hs := many_primes (by omega) (hl.trans ht') hx
  obtain ⟨s,hu,hc⟩ := plentiful B hb ha hs
  refine ⟨s,hc,fun p hp => ?_⟩
  obtain ⟨hi,he⟩ := mem_sdiff.mp (hu hp)
  obtain ⟨h₁,h₂,_⟩ := mem_primeFactors.mp hi
  obtain ⟨i,hj,hd⟩ := (h₁.prime.dvd_finset_prod_iff _).mp h₂
  refine ⟨h₁,?_,he,x+i,?_⟩
  · rw [pow_mul]
    exact (Nat.le_of_dvd ((pow_pos (by omega : 0 < n^2) _).trans_le (hx i hj).1) hd).trans
      (hx i hj).2
  rwa [← Int.dvd_natAbs,Int.natCast_dvd_natCast]

end Steps.Factors
