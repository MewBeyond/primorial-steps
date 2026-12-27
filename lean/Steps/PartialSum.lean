import Steps.PrimeJumps
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A one-sided partial summation argument retaining the square-root scale. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

lemma root_increment {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x * (Real.log (x+1) - Real.log x) ≤
      3 * (Real.sqrt (x+1) - Real.sqrt x) := by
  have hp : 0 < x := by linarith
  have hy := Real.log_le_sub_one_of_pos (show (0:ℝ) < (x+1)/x by positivity)
  rw [Real.log_div (by positivity) hp.ne',add_div,div_self hp.ne',add_sub_cancel_left] at hy
  have he : Real.sqrt (x+1) ≤ 2*Real.sqrt x := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hp.le]
    linarith
  have h₁ := Real.sqrt_le_sqrt (show x ≤ x+1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h₁)
  have h₃ := Real.sq_sqrt (show 0 ≤ x+1 by positivity)
  have h₄ := Real.sq_sqrt hp.le
  apply le_trans (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _))
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
  rw [← mul_assoc,← sq, h₄, mul_one_div_cancel hp.ne']
  linarith only [h₂,h₃,h₄]

lemma large_log {n : ℕ} (hn : 64 ≤ n) : 4 ≤ Real.log n := by
  have h : (2:ℝ)^6 ≤ n := by norm_num;exact_mod_cast hn
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith only [hh, Real.log_two_gt_d9]

lemma partial_step {b r u n : ℕ} {C : ℝ} (hn : 64 ≤ n) (hp : 0 < C)
    (hd : drift b r u n ≤ C * Real.sqrt n)
    (he : remainder b r u n ≤ 3*C * Real.sqrt n) :
    remainder b r u (n+1) ≤ 3*C * Real.sqrt (n+1:ℕ) := by
  have h := large_log hn
  have hc : countDiff b r u n ≤ C * Real.sqrt n := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.log n by linarith)
    unfold remainder at he
    linarith only [he,hd,mul_le_mul_of_nonneg_left h (show 0 ≤ C * Real.sqrt n by positivity)]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hh := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr
    (Real.log_le_log (by positivity) (show (n:ℝ) ≤ n+1 by linarith)))
  have hj := mul_le_mul_of_nonneg_left (root_increment hn') hp.le
  have hu := remainder_step b r u n
  rw [Nat.cast_add,Nat.cast_one] at hu ⊢
  linarith only [hh,hj,he,hu]

lemma transfer_count {b r u : ℕ}
    (h : Surges (fun n => countDiff b r u n * Real.log n)) : Surges (drift b r u) := by
  by_contra! hn
  unfold Surges at hn
  push_neg at hn
  obtain ⟨A,hA,ha⟩ := hn
  obtain ⟨C,hC,hp,hf⟩ := fixed_prefix (remainder b r u) 65 A
  have hd (n : ℕ) (hn : 0 < n) : drift b r u n ≤ C * Real.sqrt n :=
    (ha _ hn).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
  have he (n : ℕ) (hn : 0 < n) : remainder b r u n ≤ 3*C * Real.sqrt n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases ht : 64 ≤ n
      · exact partial_step ht hp (hd n (by omega)) (ih (by omega))
      exact (hf _ hn (by omega)).trans (mul_le_mul_of_nonneg_right
        (by linarith) (Real.sqrt_nonneg _))
  obtain ⟨n,hn,ht⟩ := h (4*C) (by positivity)
  have hu := he n hn
  unfold remainder at hu
  linarith only [hu,hd n hn,ht]

end Steps.Slope.Race
