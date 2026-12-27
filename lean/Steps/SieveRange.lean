import Steps.SieveBelow

/-! The lower endpoint and integral rounding are absorbed by a strict exponent margin. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}

lemma go_up (hβ : 0 < β) : Tendsto (fun X : ℕ => (X:ℝ)^β) atTop atTop :=
  (tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))

lemma range_lengths (ha : 0 < a) (hab : a ≤ b) (hα : α < 1)
    (hX : 1 ≤ X) (hb : (b:ℝ) ≤ (X:ℝ)^α) (hs : 2 ≤ (X:ℝ)^(1-α-β)) :
    b ≤ X ∧ (X:ℝ)^β ≤ len X a b := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx' : (0:ℝ) < X := by linarith
  have h₁ := hb.trans (Real.rpow_le_rpow_of_exponent_le hx hα.le)
  rw [Real.rpow_one] at h₁
  have hl : b ≤ X := by exact_mod_cast h₁
  have hp := ha.trans_le hab
  refine ⟨hl,le_of_mul_le_mul_left ?_ (by norm_num : (0:ℝ) < 2)⟩
  calc
    _ ≤ (X:ℝ)^(1-α-β)*(X:ℝ)^β := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = (X:ℝ)^(1-α) := by rw [← Real.rpow_add hx',sub_add_cancel]
    _ = (X:ℝ)/(X:ℝ)^α := by rw [Real.rpow_sub hx',Real.rpow_one]
    _ ≤ (X:ℝ)/b := div_le_div_of_nonneg_left hx'.le (by positivity) hb
    _ ≤ 2*(len X a b:ℝ) := (compare_len ha hab hl).2.1

lemma interval_bound (hδ : 0 < δ) (hX : 0 < X) (hβ : (X:ℝ)^β ≤ m)
    (hm : (m:ℝ) ≤ 2*((X:ℝ)/b)) :
    (m:ℝ)^(1-δ) ≤ 2*((X:ℝ)^(1-β*δ)/b) := by
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hp := (Real.rpow_pos_of_pos hx β).trans_le hβ
  rw [Real.rpow_sub hp,Real.rpow_one]
  have hv := Real.rpow_le_rpow (Real.rpow_nonneg hx.le β) hβ hδ.le
  refine le_trans (div_le_div₀ (by positivity) hm (by positivity) hv) ?_
  rw [Real.rpow_sub hx,Real.rpow_one,Real.rpow_mul hx.le]
  exact le_of_eq (by ring)


end

end Steps.Sieve
