import Steps.SieveRoots
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! Möbius inversion over square divisors, including the truncation remainder. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b d n R : ℕ}

def indicator (n : ℕ) : ℝ := if Squarefree n then 1 else 0

def value (d : ℕ) : ℝ := moebius d

def cut (R n : ℕ) : ℝ := ∑ d ∈ Icc 1 R, if d^2 ∣ n then value d else 0

lemma value_abs (d : ℕ) : |value d| ≤ 1 := by
  unfold value
  exact_mod_cast (abs_moebius_le_one (n:=d))

lemma identity (hn : 0 < n) : indicator n = ∑ d ∈ roots n, value d := by
  obtain ⟨r,hr,he⟩ := largest hn
  have hh : ∑ d ∈ r.divisors, moebius d = if r = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  rw [hr]
  unfold indicator value
  rw [← Int.cast_sum,hh]
  by_cases h : r = 1
  · simp [h,he.mp h]
  simp [h,mt he.mpr h]

def remaining (R n : ℕ) := (roots n).filter fun d => R < d

lemma remainder_eq (R : ℕ) (hn : 0 < n) :
    indicator n - cut R n = ∑ d ∈ remaining R n, value d := by
  have hs : (Icc 1 R).filter (fun d => d^2 ∣ n) = (roots n).filter (fun d => ¬ R < d) := by
    ext d
    rw [mem_filter,mem_Icc,mem_filter,root_mem hn]
    refine ⟨fun h => ⟨h.2,not_lt.mpr h.1.2⟩,fun h => ⟨⟨?_,le_of_not_gt h.2⟩,h.1⟩⟩
    exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp ((root_mem hn).mpr h.1)).1).1 hn
  rw [identity hn,cut,← sum_filter,hs,remaining,sub_eq_iff_eq_add]
  exact (sum_filter_add_sum_filter_not (roots n) (fun d => R < d) value).symm

lemma tail_price (R : ℕ) (hn : 0 < n) :
    |indicator n - cut R n| ≤ (n.divisors.card:ℝ) := by
  rw [remainder_eq R hn]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu := sum_le_sum (s:=remaining R n) (fun d _ => value_abs d)
  rw [sum_const,nsmul_eq_mul,mul_one] at hu
  refine hu.trans ?_
  exact_mod_cast card_le_card (show remaining R n ⊆ n.divisors from fun i hi =>
    (mem_filter.mp (mem_filter.mp hi).1).1)


end

end Steps.Sieve
