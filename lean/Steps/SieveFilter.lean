import Steps.SieveWeight
import Mathlib.Data.Nat.Squarefree

/-! Coprimality with the common factor is imposed exactly, even inside the truncation. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b g d e n R : ℕ}

def allowed (g n : ℕ) : ℝ := if g.Coprime n then 1 else 0

def reduced_cut (g R n : ℕ) := allowed g n * cut R n

def test (g d n : ℕ) : ℝ :=
  if d.Coprime g ∧ d^2 ∣ n then value d * allowed g n else 0

lemma allowed_eq (hg : 0 < g) (n : ℕ) :
    allowed g n = ∑ d ∈ g.divisors, if d ∣ n then value d else 0 := by
  have hh : g.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left _ hg).ne'
  have he : g.divisors.filter (fun d => d ∣ n) = (g.gcd n).divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    simp [hh,hg.ne']
  rw [← sum_filter,he]
  unfold allowed value
  rw [← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  by_cases h : g.Coprime n
  · rw [if_pos h,if_pos h.gcd_eq_one,Int.cast_one]
  rw [if_neg h,if_neg (show g.gcd n ≠ 1 from h),Int.cast_zero]

lemma reduced_sum (g R n : ℕ) :
    reduced_cut g R n = ∑ d ∈ Icc 1 R, test g d n := by
  rw [reduced_cut,cut,mul_sum]
  refine sum_congr rfl (fun d _ => ?_)
  by_cases hc : g.Coprime n
  · by_cases hd : d^2 ∣ n
    · have h := Nat.Coprime.coprime_dvd_left
        ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd) hc.symm
      simp [test,allowed,hd,h]
    simp [test,hd]
  simp [test,allowed,hc]

lemma indicator_product (hg : Squarefree g) (n : ℕ) :
    indicator (g*n) = allowed g n * indicator n := by
  simp only [indicator,allowed,Nat.squarefree_mul_iff,hg,true_and]
  split_ifs <;> norm_num <;> tauto

lemma allowed_bounds (g n : ℕ) : 0 ≤ allowed g n ∧ allowed g n ≤ 1 := by
  unfold allowed
  split_ifs <;> norm_num


end

end Steps.Sieve
