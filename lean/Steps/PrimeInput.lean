import Steps.Thirds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! From the published estimate at modulus three to the integer prime tests. -/

namespace Steps

open Nat Finset

set_option exponentiation.threshold 4096

/-- The stated Chebyshev estimate, at integer arguments and modulus three only. -/
def ThirdEstimate : Prop :=
  ∀ x r : ℕ, 8000000000 ≤ x → (r = 1 ∨ r = 2) →
    |(∑ p ∈ classPrimes r x, Real.log (p : ℝ)) - (x : ℝ) / 2| <
      (x : ℝ) / (160 * Real.log (x : ℝ))

lemma small_sandwich {n r : ℕ} (hn : 0 < n)
    (he' : |(∑ p ∈ classPrimes r n, Real.log (p : ℝ)) - (n : ℝ) / 2| ≤ (n:ℝ)/3200) :
    2 ^ (360 * n) ≤ classProduct r n ^ 500 ∧ classProduct r n ^ 500 ≤ 2 ^ (361 * n) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (classProduct r n : ℝ) := by exact_mod_cast classProduct_pos r n
  have hL : Real.log (classProduct r n : ℝ) =
      ∑ p ∈ classPrimes r n, Real.log (p : ℝ) := by
    unfold classProduct
    rw [Nat.cast_prod]
    exact Real.log_prod _ _ (fun p h => by
      exact_mod_cast (mem_filter.mp h).2.1.ne_zero)
  rw [← hL] at he'
  obtain ⟨hl, hu⟩ := abs_le.mp he'
  have H₁ : (2 : ℝ) ^ (360 * n) ≤ (classProduct r n : ℝ) ^ 500 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hl, hpos, mul_lt_mul_of_pos_right Real.log_two_lt_d9 hpos]
  have H₂ : (classProduct r n : ℝ) ^ 500 ≤ (2 : ℝ) ^ (361 * n) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hu, hpos, mul_lt_mul_of_pos_right Real.log_two_gt_d9 hpos]
  constructor
  · exact_mod_cast H₁
  · exact_mod_cast H₂

theorem prime_sandwich (he : ThirdEstimate) {n r : ℕ} (hn : 8000000000 ≤ n)
    (hr : r = 1 ∨ r = 2) :
    2 ^ (360 * n) ≤ classProduct r n ^ 500 ∧ classProduct r n ^ 500 ≤ 2 ^ (361 * n) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 20 < Real.log (n : ℝ) := by
    have hu : (2 : ℝ) ^ 32 ≤ (n : ℝ) := by exact_mod_cast (show 2 ^ 32 ≤ n by omega)
    have hv := Real.log_le_log (by positivity) hu
    rw [Real.log_pow] at hv
    norm_num at hv
    linarith [Real.log_two_gt_d9]
  have herr : (n : ℝ) / (160 * Real.log (n : ℝ)) ≤ (n : ℝ) / 3200 :=
    div_le_div_of_nonneg_left hpos.le (by norm_num) (by linarith)
  exact small_sandwich (by omega) ((he n r hn hr).le.trans herr)

theorem prime_test (he : ThirdEstimate) {m : ℕ} (hm : 2 ^ 33 ≤ m) : PrimeTest m := by
  intro r hr
  exact ⟨(prime_sandwich he (by omega) hr).2, (prime_sandwich he (by omega) hr).1,
    (prime_sandwich he (by omega) hr).1⟩

end Steps
