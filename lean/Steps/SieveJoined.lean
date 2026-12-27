import Steps.SievePair
import Steps.SieveProduct

/-! The price of one small square after imposing the coprimality filter. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b g d e n R : ℕ}

lemma joined (m a b g d : ℕ) (hg : 0 < g) (hc : d.Coprime g) :
    ∑ i ∈ range m, test g d (a+i*b) =
      ∑ e ∈ g.divisors, (multiples m a b (d^2*e)).card * (value d*value e) := by
  simp only [test_eq hg hc]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma joined_error (m : ℕ) (hg : 0 < g) (ha : a.Coprime b) (hd : 0 < d) :
    |∑ i ∈ range m, test g d (a+i*b) - (m:ℝ)*(coeff (g*b) d * factor b g)| ≤
      (g.divisors.card:ℝ) := by
  by_cases hc : d.Coprime g
  swap
  · have hh : ¬d.Coprime (g*b) := fun h => hc (Nat.coprime_mul_iff_right.mp h).1
    simp [test,coeff,hc,hh]
  rw [joined _ _ _ _ _ hg hc,factor_value,mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h₁ (e) (he : e ∈ g.divisors) :
      |(multiples m a b (d^2*e)).card * (value d*value e) -
        (m:ℝ)*(coeff (g*b) d * penalty b e)| ≤ 1 := by
    rw [← joint_weight hc]
    have he' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hg
    refine weighted_class ha (by positivity) ?_ m
    rw [abs_mul]
    exact (mul_le_mul (value_abs _) (value_abs _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum h₁

lemma reduced_error (m R : ℕ) (hg : 0 < g) (ha : a.Coprime b) :
    |∑ i ∈ range m, reduced_cut g R (a+i*b) -
      (m:ℝ)*(mass (g*b) R * factor b g)| ≤ (R:ℝ)*g.divisors.card := by
  simp only [reduced_sum,mass]
  rw [sum_comm,sum_mul,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh := sum_le_sum (s:=Icc 1 R)
    (fun d hd => joined_error m hg ha (mem_Icc.mp hd).1)
  simpa only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] using hh


end

end Steps.Sieve
