import Steps.SieveFactor

/-! Euler factors and a uniform lower bound for the correction. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b g d e n R : ℕ}

lemma factor_decomp (b : ℕ) (hg : Squarefree g) :
    factor b g = ∏ p ∈ g.primeFactors, factor b p := by
  rw [IsMultiplicative.multiplicative_factorization _ (factor_mul b) hg.ne_zero]
  refine prod_congr g.support_factorization ?_
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  simp only [Nat.factorization_eq_one_of_squarefree hg hp hd,pow_one]

lemma card_decomp (hg : Squarefree g) :
    (g.divisors.card:ℝ) = ∏ _p ∈ g.primeFactors, (2:ℝ) := by
  rw [Nat.card_divisors hg.ne_zero,Nat.cast_prod]
  refine prod_congr rfl (fun p hp => ?_)
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hg hp hd]
  norm_num

theorem factor_bounds (b : ℕ) (hg : Squarefree g) :
    0 ≤ factor b g ∧ factor b g ≤ 1 ∧ 1 ≤ (g.divisors.card:ℝ)*factor b g := by
  have h (p) (hp : p ∈ g.primeFactors) := factor_prime_bounds b (Nat.prime_of_mem_primeFactors hp)
  have hh (p) (hp : p ∈ g.primeFactors) : 0 ≤ factor b p := by linarith [(h p hp).1]
  rw [factor_decomp b hg,card_decomp hg,← prod_mul_distrib]
  refine ⟨prod_nonneg hh,?_,?_⟩
  · simpa using prod_le_prod hh (fun p hp => (h p hp).2)
  · simpa using prod_le_prod (s:=g.primeFactors) (f:=fun _ => (1:ℝ))
      (g:=fun p => 2*factor b p) (fun _ _ => zero_le_one)
      (fun p hp => by linarith [(h p hp).1])


end

end Steps.Sieve
