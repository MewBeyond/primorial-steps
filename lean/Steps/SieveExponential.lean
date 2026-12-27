import Steps.SieveRigid
import Steps.SievePrimorial

/-! An elementary exponential lower estimate, with room between two real exponents. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}
variable {p r s t U : ℕ} {c : ℝ}

open Real

lemma big_product {n : ℕ} {x : ℝ} (hn : 512 ≤ n) (hx : x / log 4 ≤ n) :
    exp x < ((primorial (6*n)):ℝ) := by
  have hlog : 0 < log 4 := log_pos (by norm_num)
  have hp : 4^n < primorial (6*n) := by
    have h := primorial_lower (show 512 ≤ 3*n by omega)
    rw [show 2*(3*n) = 6*n by ring] at h
    exact (Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)).trans_lt h
  refine (exp_le_exp.mpr ((div_le_iff₀ hlog).mp hx)).trans_lt ?_
  rw [← Real.log_pow,exp_log (by positivity)]
  exact_mod_cast hp

lemma big_cutoff (hc : 0 < c) (hd : c < δ) :
    ∀ᶠ X : ℕ in atTop, ∃ U : ℕ, (U:ℝ) ≤ (X:ℝ)^δ ∧
      exp ((X:ℝ)^c) < (primorial U:ℝ) := by
  have hlog : 0 < log 4 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 1,
    (go_up hc).eventually (eventually_ge_atTop (512*log 4)),
    (go_up (sub_pos.mpr hd)).eventually (eventually_ge_atTop (6*(1/log 4+1)))]
    with X hX hx hh
  let n := ⌈(X:ℝ)^c/log 4⌉₊
  have hv : (X:ℝ)^c/log 4 ≤ n := Nat.le_ceil _
  have hn : 512 ≤ n := by
    have := ((le_div_iff₀ hlog).mpr hx).trans hv
    exact_mod_cast this
  refine ⟨6*n,?_,big_product hn hv⟩
  have hp : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hu := Real.one_le_rpow hp hc.le
  have hy : (n:ℝ) ≤ (X:ℝ)^c/log 4+1 := (Nat.ceil_lt_add_one (by positivity)).le
  push_cast
  calc
    _ ≤ 6*(1/log 4+1)*(X:ℝ)^c := by
      rw [div_eq_mul_inv] at hy ⊢
      linarith only [hu,hy]
    _ ≤ (X:ℝ)^(δ-c)*(X:ℝ)^c := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [← Real.rpow_add (by linarith : (0:ℝ)<X),sub_add_cancel]


end

end Steps.Sieve
