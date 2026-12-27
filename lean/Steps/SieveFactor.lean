import Steps.SieveWeight
import Mathlib.Data.Nat.Squarefree

/-! The density correction from a squarefree common factor, including primes already in the step. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b g d e n R : ℕ}

def penalty (b : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d.Coprime b then value d / d else 0,by simp⟩

lemma penalty_value (b d : ℕ) :
    penalty b d = if d.Coprime b then value d / d else 0 := rfl

lemma value_mul (h : d.Coprime e) : value (d*e) = value d * value e := by
  unfold value
  rw [isMultiplicative_moebius.map_mul_of_coprime h,Int.cast_mul]

lemma penalty_mul (b : ℕ) : IsMultiplicative (penalty b) := by
  refine ⟨by simp [penalty_value,value],?_⟩
  intro x y h
  simp only [penalty_value,Nat.coprime_mul_iff_left,value_mul h,Nat.cast_mul]
  split_ifs <;> first | exact (div_mul_div_comm _ _ _ _).symm | exact (mul_zero _).symm | exact (zero_mul _).symm | tauto

def factor (b : ℕ) : ArithmeticFunction ℝ := penalty b * zeta

lemma factor_value (b g : ℕ) : factor b g = ∑ d ∈ g.divisors, penalty b d := coe_mul_zeta_apply

lemma factor_mul (b : ℕ) : IsMultiplicative (factor b) :=
  (penalty_mul b).mul isMultiplicative_zeta.natCast

lemma factor_prime (b : ℕ) {p : ℕ} (hp : p.Prime) :
    factor b p = if p.Coprime b then 1-1/(p:ℝ) else 1 := by
  rw [factor_value,Nat.Prime.divisors hp]
  have h : 1 ≠ p := hp.one_lt.ne
  simp [penalty_value,value,h,moebius_apply_prime hp]
  split_ifs <;> ring

lemma factor_prime_bounds (b : ℕ) {p : ℕ} (hp : p.Prime) :
    1/2 ≤ factor b p ∧ factor b p ≤ 1 := by
  have h₁ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h₁
  have h₃ : (0:ℝ) ≤ 1/p := by positivity
  rw [factor_prime b hp]
  split_ifs <;> constructor <;> linarith


end

end Steps.Sieve
