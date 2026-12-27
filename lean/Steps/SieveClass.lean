import Steps.SieveAP

/-! One unit of error per small divisor, without any restriction on the start. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b d n R : ℕ}

def coeff (b d : ℕ) : ℝ := if d.Coprime b then value d / (d:ℝ)^2 else 0

def mass (b R : ℕ) : ℝ := ∑ d ∈ Icc 1 R, coeff b d

lemma floor_error {u k : ℕ} (hk : 0 < k) (hl : m/k ≤ u) (hu : u ≤ m/k+1) :
    |(u:ℝ)-(m:ℝ)/k| ≤ 1 := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have ha : ((m/k:ℕ):ℝ) ≤ (m:ℝ)/k := by
    apply (le_div_iff₀ hp).mpr
    exact_mod_cast Nat.div_mul_le_self m k
  have hb : (m:ℝ)/k < ((m/k:ℕ):ℝ)+1 := by
    apply (div_lt_iff₀ hp).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (m/k))
  have hh : ((m/k:ℕ):ℝ) ≤ u := by exact_mod_cast hl
  have hg : (u:ℝ) ≤ ((m/k:ℕ):ℝ)+1 := by exact_mod_cast hu
  rw [abs_le]
  constructor <;> linarith

lemma class_price (hc : a.Coprime b) (hd : 0 < d) (m : ℕ) :
    |(multiples m a b (d^2)).card * value d - (m:ℝ)*coeff b d| ≤ 1 := by
  unfold coeff
  split_ifs with ht
  · have hh := floor_error (Nat.pow_pos hd : 0 < d^2)
      (count_low (Nat.pow_pos hd) (ht.pow_left 2) a m) (count_high (ht.pow_left 2) a m)
    rw [Nat.cast_pow] at hh
    rw [show (multiples m a b (d^2)).card * value d - (m:ℝ)*(value d/(d:ℝ)^2) =
        ((multiples m a b (d^2)).card-(m:ℝ)/(d:ℝ)^2)*value d by ring,abs_mul]
    exact (mul_le_mul hh (value_abs d) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  simp [count_empty hc ht]

lemma cut_swap (m R a b : ℕ) :
    ∑ i ∈ range m, cut R (a+i*b) =
      ∑ d ∈ Icc 1 R, (multiples m a b (d^2)).card * value d := by
  unfold cut
  rw [sum_comm]
  refine sum_congr rfl (fun d _ => ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma short_error (m R : ℕ) (hc : a.Coprime b) :
    |∑ i ∈ range m, cut R (a+i*b) - (m:ℝ)*mass b R| ≤ R := by
  rw [cut_swap,mass,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (1:ℝ))
    (fun d hd => class_price hc (mem_Icc.mp hd).1 m)).trans ?_
  simp [Nat.card_Icc]


end

end Steps.Sieve
