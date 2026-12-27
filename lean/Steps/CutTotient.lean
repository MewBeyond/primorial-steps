import Steps.CutCofinal

/-! Two elementary lower bounds for the available margin. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def shiftedPrimes (b : ℕ) := ∏ p ∈ b.primeFactors, (p-1)

lemma shifted_pos (b : ℕ) : 0 < shiftedPrimes b :=
  prod_pos fun _ hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt

lemma totient_shift (b : ℕ) :
    (b.totient:ℝ) * rad b = (b:ℝ) * shiftedPrimes b := by
  exact_mod_cast Nat.totient_mul_prod_primeFactors b

lemma enough_iff {b : ℕ} (hb : 0 < b) (B : ℝ) :
    Enough b B ↔ B * (rad b : ℝ)^3 ≤ b * (shiftedPrimes b : ℝ)^2 := by
  have hr : 0 < (rad b : ℝ) := by exact_mod_cast rad_pos b
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  unfold Enough
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hr),← mul_pow,mul_comm (rad b:ℝ) (b.totient:ℝ),totient_shift,mul_pow]
  rw [show (rad b : ℝ)^2*(B*b*rad b) = b * (B * (rad b:ℝ)^3) by ring]
  rw [show (b:ℝ)^2*(shiftedPrimes b:ℝ)^2 = b*(b*(shiftedPrimes b:ℝ)^2) by ring]
  exact mul_le_mul_iff_right₀ hp

lemma enough_crude {b : ℕ} (hb : 0 < b) {B : ℝ} (h : B * (rad b:ℝ)^3 ≤ b) :
    Enough b B := by
  rw [enough_iff hb]
  exact h.trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ shiftedPrimes b from shifted_pos b))))

lemma shifted_one {p : ℕ} (hp : p.Prime) :
    p^3 ≤ ((if p = 2 then 8 else 1)*(if p = 3 then 2 else 1))*(p-1)^4 := by
  rcases eq_or_ne p 2 with rfl|h2
  · decide
  rcases eq_or_ne p 3 with rfl|h3
  · decide
  rw [if_neg h2,if_neg h3,one_mul,one_mul]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ p by have := hp.two_le; omega)
  rw [show 4+k-1=3+k by omega,
    show (3+k)^4=(4+k)^3+(k^4+11*k^3+42*k^2+60*k+17) by ring]
  omega

lemma shifted_bound (b : ℕ) : rad b ^ 3 ≤ 16 * shiftedPrimes b ^ 4 := by
  have h := prod_le_prod' (s:=b.primeFactors)
    (fun _ hp => shifted_one (Nat.prime_of_mem_primeFactors hp))
  simp only [prod_mul_distrib,Finset.prod_pow,prod_ite_eq'] at h
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  split <;> split <;> norm_num

lemma enough_sharp {b : ℕ} (hb : 0 < b) {B : ℝ}
    (h : 16 * B^2 * (rad b:ℝ)^3 ≤ (b:ℝ)^2) : Enough b B := by
  rw [enough_iff hb]
  have hs : (rad b:ℝ)^3 ≤ 16 * (shiftedPrimes b:ℝ)^4 := by exact_mod_cast shifted_bound b
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (B^2 * (rad b:ℝ)^3) * (rad b:ℝ)^3 := by ring
    _ ≤ (B^2 * (rad b:ℝ)^3) * (16 * (shiftedPrimes b:ℝ)^4) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 16 * B^2 * (rad b:ℝ)^3 * (shiftedPrimes b:ℝ)^4 := by ring
    _ ≤ (b:ℝ)^2 * (shiftedPrimes b:ℝ)^4 :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

end

end Steps.Inverse
