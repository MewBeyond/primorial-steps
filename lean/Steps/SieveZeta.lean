import Steps.SieveEuler
import Steps.SieveDensity
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact local factors and a sharp uniform lower bound for the density. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Real

variable {m n b p : ℕ}

lemma series_one : series 1 = π^2/6 := by
  simpa [series,term] using hasSum_zeta_two.tsum_eq

lemma series_eq (hb : b ≠ 0) :
    series b = (π^2/6)*∏ p ∈ b.primeFactors, (1-1/(p:ℝ)^2) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases h : b = 1
    · simp [h,series_one]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    let k := b/p
    have he : p*k = b := Nat.mul_div_cancel' hd
    have hk : k ≠ 0 := fun h => hb (by rw [← he,h,mul_zero])
    have ht : k < b := Nat.div_lt_self (Nat.pos_of_ne_zero hb) hp.one_lt
    have hv := ih k ht hk
    conv_lhs => rw [← he]
    conv_rhs => rw [← he,Nat.primeFactors_mul hp.ne_zero hk,hp.primeFactors,
      singleton_union]
    by_cases hz : p ∣ k
    · rw [insert_eq_of_mem (Nat.mem_primeFactors.mpr ⟨hp,hz,hk⟩),series_same hp hz,hv]
    have hx : p ∉ k.primeFactors := fun h => hz (Nat.mem_primeFactors.mp h).2.1
    rw [series_add hp (hp.coprime_iff_not_dvd.mpr hz),prod_insert hx,hv]
    ring

theorem density_exact (hb : b ≠ 0) :
    density b = 6/π^2 / ∏ p ∈ b.primeFactors, (1-1/(p:ℝ)^2) := by
  have hp := reciprocal b
  rw [series_eq hb] at hp
  have hn := right_ne_zero_of_mul (right_ne_zero_of_mul (hp.trans_ne one_ne_zero))
  rw [eq_div_iff hn,eq_div_iff (by positivity : π^2 ≠ 0)]
  linarith only [hp]

lemma density_lower (b : ℕ) : 6/π^2 ≤ density b := by
  have he := (term_summable b).tsum_le_tsum (fun n => (term_bound b n).2)
    hasSum_zeta_two.summable
  rw [hasSum_zeta_two.tsum_eq] at he
  have ht := (reciprocal b).symm.le.trans (mul_le_mul_of_nonneg_left he
    (by linarith [(density_bounds b).1] : 0 ≤ density b))
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

lemma half_basel : (1:ℝ)/2 < 6/π^2 := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [pi_lt_d2,pi_pos]


end

end Steps.Sieve
