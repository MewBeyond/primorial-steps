import Steps.ThreeSquares
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Rational approximation to a fixed real kth root. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma real_factor {x y A : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ A) (hy' : y ≤ A)
    (j : ℕ) : |x^(j+1)-y^(j+1)| ≤ (j+1:ℝ)*A^j*|x-y| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' x (j+1),pow_succ' y (j+1)]
    refine (abs_sub_le _ (x*y^(j+1)) _).trans ?_
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg (pow_nonneg hy _)]
    refine (add_le_add (mul_le_mul hx' ih (abs_nonneg _) (hx.trans hx'))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hy' _) (abs_nonneg _))).trans_eq ?_
    rw [Nat.cast_succ,pow_succ]
    ring

lemma root_separate {k p q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    p^k ≠ 2*q^k := by
  intro he
  have ht := congrArg (fun n : ℕ => n.factorization 2) he
  dsimp only at ht
  rw [Nat.factorization_pow, Nat.factorization_mul (by decide) (by positivity),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,Nat.prime_two.factorization_self] at ht
  have hd : k ∣ 1 := (Nat.dvd_add_left (dvd_mul_right k (q.factorization 2))).mp
    (ht ▸ dvd_mul_right _ _)
  have := Nat.le_of_dvd (by decide) hd
  omega

lemma rounded_root {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ q ≤ n ∧
      |(p:ℝ)^k-2*(q:ℝ)^k| * (n+1:ℝ) ≤ k*(3*q:ℝ)^(k-1) := by
  let z : ℝ := 2^((k:ℝ)⁻¹)
  have he : z^k = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hl : 1 ≤ z := Real.one_le_rpow (by norm_num) (by positivity)
  have hu : z ≤ 2 := by
    have hg : 1 ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (inv_le_one_of_one_le₀ hg)).trans_eq (Real.rpow_one _)
  obtain ⟨q,hq,hqn,hg⟩ := Real.exists_nat_abs_mul_sub_round_le z hn
  let r := round ((q:ℝ)*z)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hr : |(q:ℝ)*z-r| < 1 :=
    hg.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith [show (0:ℝ) < n by positivity]))
  have hp' : (0:ℝ) < r := by
    have := (abs_lt.mp hr).2
    nlinarith
  have hp : 0 < r := by exact_mod_cast hp'
  let p := r.toNat
  have ht : (p:ℝ)=r := by exact_mod_cast (Int.toNat_of_nonneg hp.le)
  have hx : 0 < (p:ℝ) := ht.symm ▸ hp'
  have h₁ : (p:ℝ) ≤ 3*q := by
    have := (abs_lt.mp hr).1
    nlinarith
  have h₂ : (q:ℝ)*z ≤ 3*q := by nlinarith
  have hm := real_factor hx.le (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ z)) h₁ h₂ (k-1)
  rw [show k-1+1=k by omega,← Nat.cast_succ,show (k-1).succ=k by omega,
    mul_pow,he,mul_comm _ (2:ℝ),ht,abs_sub_comm (r:ℝ)] at hm
  refine ⟨p,q,by exact_mod_cast hx,hq,hqn,?_⟩
  rw [ht]
  have hs := (le_div_iff₀ (by positivity)).mp hg
  refine (mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ n+1)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (mul_one _)

end Steps.Spacing
