import Steps.SieveSeries

/-! The coprime reciprocal-square sum is exactly the inverse density. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {d n b : ℕ}

def term (b d : ℕ) : ℝ := if d.Coprime b then 1/(d:ℝ)^2 else 0

def series (b : ℕ) := ∑' d, term b d

lemma term_bound (b d : ℕ) : 0 ≤ term b d ∧ term b d ≤ 1/(d:ℝ)^2 := by
  unfold term
  split_ifs <;> constructor <;> first | positivity | exact le_rfl

lemma term_summable (b : ℕ) : Summable (term b) :=
  Summable.of_nonneg_of_le (fun d => (term_bound b d).1) (fun d => (term_bound b d).2)
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

lemma term_product (b i j : ℕ) : coeff b i * term b j = value i * term b (i*j) := by
  simp only [coeff,term,Nat.coprime_mul_iff_left,Nat.cast_mul,mul_pow]
  split_ifs <;> first | ring1 | tauto

lemma value_sum (n : ℕ) : ∑ d ∈ n.divisors, value d = if n = 1 then 1 else 0 := by
  unfold value
  rw [← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  simp

lemma finite_product (b n : ℕ) :
    ∑ p ∈ n.divisorsAntidiagonal, coeff b p.1 * term b p.2 = if n = 1 then 1 else 0 := by
  have h : ∑ p ∈ n.divisorsAntidiagonal, coeff b p.1 * term b p.2 =
      ∑ p ∈ n.divisorsAntidiagonal, value p.1 * term b n := by
    refine sum_congr rfl fun p hp => ?_
    rw [term_product,(Nat.mem_divisorsAntidiagonal.mp hp).1]
  rw [h,← sum_mul,Nat.sum_divisorsAntidiagonal (fun i _ => value i),value_sum]
  split
  · subst n
    simp [term]
  simp

open Set in
lemma product_fibre (b n : ℕ) :
    ∑' p : (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {n}, coeff b p.val.1 * term b p.val.2 =
      if n = 1 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    have h : ∀ p : (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {0},
        coeff b p.val.1 * term b p.val.2 = 0 := by
      intro p
      rw [term_product,show p.val.1*p.val.2=0 from p.property]
      simp [term]
    simp [h]
  rw [show (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {n} = n.divisorsAntidiagonal by ext;simp [hn],
    Finset.tsum_subtype' n.divisorsAntidiagonal (fun p => coeff b p.1 * term b p.2)]
  exact finite_product b n

theorem reciprocal (b : ℕ) : density b * series b = 1 := by
  have hf : Summable (coeff b) := (absolutely b).of_abs
  have hg := term_summable b
  have hv : Summable (fun d => ‖coeff b d‖) := by simpa [Real.norm_eq_abs] using absolutely b
  have hu : Summable (fun d => ‖term b d‖) := by simpa [Real.norm_eq_abs] using hg.abs
  have ht := summable_mul_of_summable_norm hv hu
  have hh := (hf.hasSum.mul hg.hasSum ht).tsum_fiberwise (fun p : ℕ × ℕ => p.1*p.2)
  simp only [product_fibre] at hh
  simpa using hh.tsum_eq.symm


end

end Steps.Sieve
