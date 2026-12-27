import Steps.SieveClass
import Mathlib.Analysis.PSeries

/-! The coprime Möbius density as an absolutely convergent real series. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology

variable {m N a b d n R : ℕ}

def density (b : ℕ) : ℝ := ∑' d, coeff b d

lemma coeff_le (b d : ℕ) : |coeff b d| ≤ 1/(d:ℝ)^2 := by
  unfold coeff
  split_ifs
  · rw [abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
    exact div_le_div_of_nonneg_right (value_abs _) (sq_nonneg _)
  rw [abs_zero]
  positivity

lemma absolutely (b : ℕ) : Summable (fun d => |coeff b d|) := by
  refine Summable.of_norm_bounded
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)) (fun d => ?_)
  rw [Real.norm_eq_abs,abs_abs]
  exact coeff_le _ _

lemma mass_range (b R : ℕ) : mass b R = ∑ d ∈ range (R+1), coeff b d := by
  have he : Icc 1 R = (range (R+1)).erase 0 := by
    ext d
    rw [mem_Icc,mem_erase,mem_range]
    omega
  rw [mass,he,sum_erase_eq_sub (by simp : 0 ∈ range (R+1))]
  simp [coeff]

lemma mass_step (b R : ℕ) : mass b (R+1) = mass b R + coeff b (R+1) := by
  rw [mass_range,mass_range,sum_range_succ]

lemma mass_limit (b : ℕ) : Tendsto (mass b) atTop (𝓝 (density b)) := by
  have hh : Summable (coeff b) := summable_abs_iff.mp (absolutely b)
  have ht := hh.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  exact ht.congr' (Eventually.of_forall fun i => (mass_range b i).symm)


end

end Steps.Sieve
