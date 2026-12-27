import Steps.SieveClass
import Steps.SieveFactor
import Steps.SieveFilter

/-! Count one small square and one divisor of the common factor simultaneously. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b g d e n R : ℕ}

lemma weighted_class {c : ℝ} (ha : a.Coprime b) (hd : 0 < d) (hv : |c| ≤ 1) (m : ℕ) :
    |(multiples m a b d).card * c - (m:ℝ)*(if d.Coprime b then c/d else 0)| ≤ 1 := by
  split_ifs with ht
  · have hh := floor_error hd (count_low hd ht a m) (count_high ht a m)
    rw [show (multiples m a b d).card * c - (m:ℝ)*(c/d) =
      ((multiples m a b d).card-(m:ℝ)/d)*c by ring,abs_mul]
    exact (mul_le_mul hh hv (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have he : multiples m a b d = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi => ht ?_
    exact Nat.Coprime.coprime_dvd_left (mem_filter.mp hi).2
      ((Nat.coprime_add_mul_right_left a b i).mpr ha)
  simp [he]

lemma joint_weight (hd : d.Coprime g) (b e : ℕ) :
    (if (d^2*e).Coprime b then value d*value e/(d^2*e:ℕ) else 0) =
      coeff (g*b) d * penalty b e := by
  have hh : (d^2).Coprime b ↔ d.Coprime b := by
    exact ⟨fun h => h.coprime_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)),fun h => h.pow_left _⟩
  simp only [coeff,penalty_value,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,hh]
  rw [Nat.cast_mul,Nat.cast_pow]
  split_ifs <;> first | exact (div_mul_div_comm _ _ _ _).symm | exact (mul_zero _).symm | exact (zero_mul _).symm | tauto

lemma test_eq (hg : 0 < g) (hd : d.Coprime g) (n : ℕ) :
    test g d n = ∑ e ∈ g.divisors,
      if d^2*e ∣ n then value d*value e else 0 := by
  by_cases h : d^2 ∣ n
  swap
  · rw [test,if_neg (fun he => h he.2)]
    symm
    exact sum_eq_zero (fun e _ => if_neg (fun he => h ((dvd_mul_right _ _).trans he)))
  rw [test,if_pos ⟨hd,h⟩,allowed_eq hg,mul_sum]
  refine sum_congr rfl (fun e he => ?_)
  have hc := (hd.pow_left 2).coprime_dvd_right (Nat.mem_divisors.mp he).1
  have hx : d^2*e ∣ n ↔ d^2 ∣ n ∧ e ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases k : e ∣ n <;> simp [h,k,hx]


end

end Steps.Sieve
