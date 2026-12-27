import Steps.DivisorEstimate
import Mathlib.Analysis.SpecificLimits.Normed

/-! All fixed moments of the divisor count have a linear majorant. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

open Nat

lemma exponential (k : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ e : ℕ, (e+1)^k ≤ C*2^e := by
  have he := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1:ℝ) < 2 by norm_num)).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨l,hl⟩ := eventually_atTop.1 he
  refine ⟨(l+1)^k + 2,by omega,fun e => ?_⟩
  rcases le_or_gt l (e+1) with h|h
  · have hx : (e+1)^k ≤ 2^(e+1) := by
      have hv : ((e+1:ℕ):ℝ)^k / 2^(e+1) < 1 := hl _ h
      have := (div_lt_one (by positivity : (0:ℝ)<2^(e+1))).mp hv
      exact_mod_cast this.le
    rw [pow_succ'] at hx
    exact hx.trans (Nat.mul_le_mul_right _ (by omega))
  exact (Nat.pow_le_pow_left (by omega : e+1 ≤ l+1) k).trans
    ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)))

lemma factor_price {k C p : ℕ} (hc : ∀ e : ℕ, (e+1)^k ≤ C*2^e) (hp : p.Prime) (e : ℕ) :
    (e+1)^k ≤ (if p < 2^k then C else 1) * p^e := by
  split
  · exact (hc e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le _))
  next h =>
    rw [one_mul]
    refine (Nat.pow_le_pow_left (first_power e) _).trans ?_
    rw [← pow_mul,mul_comm e,pow_mul]
    exact Nat.pow_le_pow_left (not_lt.mp h) _

theorem divisor_moment (k : ℕ) : ∃ D : ℕ, ∀ b : ℕ, 0 < b → b.divisors.card^k ≤ D*b := by
  obtain ⟨C,hC,hc⟩ := exponential k
  refine ⟨C^(2^k),fun b hb => ?_⟩
  let P := b.primeFactors
  have hs : P.filter (fun p => p < 2^k) ⊆ range (2^k) :=
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  have he : (∏ p ∈ P, p ^ b.factorization p) = b := Nat.factorization_prod_pow_eq_self hb.ne'
  refine (Nat.pow_le_pow_left (divisor_product hb) k).trans ?_
  rw [← Finset.prod_pow]
  refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun p hp => factor_price hc (Nat.prime_of_mem_primeFactors hp) (b.factorization p))).trans ?_
  rw [prod_mul_distrib, ← Finset.prod_filter, he,prod_const]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hC ((card_le_card hs).trans_eq (card_range _)))


end

end Steps.Box
