import Steps.CutTotient
import Mathlib.Topology.Algebra.Order.Floor

/-! A single nested sequence of moduli, or any cofinal set of powerful moduli, detects every character. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

lemma factorial_radical (n : ℕ) : rad n.factorial = primorial n := by
  unfold rad primorial
  refine prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Nat.mem_primeFactors_of_ne_zero (Nat.factorial_pos n).ne',
    mem_filter,mem_range,Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2,h.1⟩,
    fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1⟩⟩

theorem factorial_adequate : Adequate Nat.factorial := by
  intro q hq B hB
  have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop (64:ℝ)).const_mul B
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop q,ht.eventually (gt_mem_nhds zero_lt_one)] with n hn he
  refine ⟨Nat.factorial_pos n,Nat.dvd_factorial hq hn,enough_crude (Nat.factorial_pos n) ?_⟩
  have hv : B * ((64:ℝ)^n / n.factorial) < 1 := he
  rw [← mul_div_assoc,div_lt_iff₀ (by exact_mod_cast Nat.factorial_pos n :
    0 < (n.factorial:ℝ)),one_mul] at hv
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hB)) hv.le
  rw [factorial_radical,show (64:ℝ) = 4^3 by norm_num,← pow_mul,mul_comm 3 n,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast primorial_le_4_pow n) _

lemma enough_powerful {b : ℕ} (hb : Full 2 b) {B : ℝ}
    (ht : (16 * B^2)^2 ≤ (b:ℝ)) : Enough b B := by
  have h : rad b^2 ∣ b := power_product (s:=b.primeFactors)
    (fun _ h => Nat.prime_of_mem_primeFactors h)
    (fun _ h => hb.2 _ (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h))
  have hh : (rad b:ℝ)^2 ≤ b := by exact_mod_cast Nat.le_of_dvd hb.1 h
  refine enough_sharp hb.1 (le_of_sq_le_sq ?_ (by positivity))
  calc
    _ = (16 * B^2)^2 * ((rad b:ℝ)^2)^3 := by ring
    _ ≤ (b:ℝ) * (b:ℝ)^3 := mul_le_mul ht (pow_le_pow_left₀ (by positivity) hh _)
      (by positivity) (by positivity)
    _ = _ := by ring

def PowerfulTests (κ : ℕ → ℕ → ℕ) :=
  ∀ q : ℕ, 0 < q → ∃ b : ℕ, Full 2 b ∧ q ∣ b ∧ Moment (loss κ b)

lemma powerful_cover {κ : ℕ → ℕ → ℕ} (h : PowerfulTests κ) : Cover κ := by
  intro q hq B _
  obtain ⟨N,hN⟩ := exists_nat_gt ((16 * B^2)^2)
  obtain ⟨b,hb,hd,hm⟩ := h ((N+1)*q) (by positivity)
  have hv : N ≤ b := (Nat.le_succ N).trans
    ((Nat.le_mul_of_pos_right (N+1) hq).trans (Nat.le_of_dvd hb.1 hd))
  exact ⟨b,hb.1,(dvd_mul_left q _).trans hd,
    enough_powerful hb (hN.le.trans (Nat.cast_le.mpr hv)),hm⟩

lemma square_full {q : ℕ} (hq : 0 < q) : Full 2 (q^2) :=
  ⟨by positivity,fun _ hp hd => pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2⟩

theorem powerful_test {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) :
    PowerfulTests κ ↔ PrimitiveGRH := by
  refine ⟨fun h => strip_primitive (no_escape hk (powerful_cover h)),fun h q hq => ?_⟩
  have hh := square_full hq
  exact ⟨q^2,hh,dvd_pow_self _ (by decide),
    forward_low hk hh.1 (prime_estimates (primitive_strip h) _ hh.1)⟩

theorem factorial_test {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) :
    CofinalTests κ Nat.factorial ↔ PrimitiveGRH := chain_test hk factorial_adequate

theorem cover_test {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) :
    Cover κ ↔ PrimitiveGRH :=
  ⟨fun h => strip_primitive (no_escape hk h),fun h => powerful_cover ((powerful_test hk).mpr h)⟩

end

end Steps.Inverse
