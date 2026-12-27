import Steps.Boundary

/-! The prime number theorem for a *fixed* modulus, and its use for
    the least representative of each possible starting class. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

open Filter

def Law (b : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ r : ℕ, r.Coprime b →
    |phi b * mass (primes b r 1 n) - n| ≤ ε * n

lemma reindex {b a j : ℕ} (hb : 0 < b) (ha : a.Coprime b) (hj : j ∈ units b) :
    ∃ r : ℕ, r.Coprime b ∧ ∀ x, primes b a j x = primes b r 1 x := by
  have hc := (mem_units.mp hj).2.2
  obtain ⟨r,_,hr⟩ := solve_mod hb hc a
  rw [mul_comm r] at hr
  refine ⟨r,(pair_coprime ha hr).2,fun x => ?_⟩
  ext p
  rw [mem_primes,mem_primes,one_mul]
  have h : j*p ≡ a [MOD b] ↔ p ≡ r [MOD b] :=
    ⟨fun h => Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one (h.trans hr.symm),
     fun h => (h.mul_left j).trans hr⟩
  rw [h]

lemma profile_estimate {b C : ℕ} (hb : 0 < b) (hP : Law b) (hC : 0 < C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, a.Coprime b → ∀ j ∈ units b, ∀ x : ℕ,
      m-1 ≤ x → x ≤ C*m → |phi b*mass (primes b a j x) - x| ≤ ε*m := by
  have hc : (0 : ℝ) < C := by exact_mod_cast hC
  obtain ⟨N,hN⟩ := hP (ε/C) (div_pos hε hc)
  filter_upwards [eventually_ge_atTop (N+1)] with m hm a ha j hj x hx hu
  obtain ⟨r,hr,he⟩ := reindex hb ha hj
  rw [he]
  refine (hN x (by omega) r hr).trans ?_
  have ht : (x : ℝ) ≤ C*(m : ℝ) := by exact_mod_cast hu
  refine (mul_le_mul_of_nonneg_left ht (div_pos hε hc).le).trans_eq ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']

lemma eventually_scale {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, B < ε*m := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B/ε)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [mul_comm]
  exact (div_lt_iff₀ hε).mp (hn.trans_le (by exact_mod_cast hm))

lemma rate_identity (m : ℕ) {b : ℕ} (hb : 0 < b) :
    ∑ j ∈ units b, (b : ℝ)/j*m = phi b * (rate b * m) := by
  rw [← Finset.sum_mul, ← mul_assoc, rate, mul_div_cancel₀ _ (phi_pos hb).ne']

lemma initial_upper {b : ℕ} (hb : 0 < b) (hP : Law b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r ∈ units b,
        Real.log (cost m r b : ℝ) ≤ (rate b + ε)*m := by
  filter_upwards [profile_estimate hb hP hb hε, eventually_ge_atTop 1] with m hp hm r hr
  obtain ⟨_,hrb,hc⟩ := mem_units.mp hr
  have ht : top m r b ≤ b*m := by
    unfold top
    rw [mul_comm (m-1), Nat.mul_sub, Nat.mul_one]
    have := Nat.le_mul_of_pos_right b hm
    omega
  have hl (j : ℕ) (hj : j ∈ units b) :
      phi b*mass (primes b r j (endPoint m r b j)) ≤ (b : ℝ)/j*m + ε*m := by
    have h := (abs_le.mp (hp r hc j hj _ (end_lower hj) (end_le.trans ht))).2
    linarith only [h,initial_end hm hrb hj]
  have h := Finset.sum_le_sum hl
  rw [← Finset.mul_sum, Finset.sum_add_distrib,rate_identity _ hb, Finset.sum_const,
    nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (phi_pos hb)
  rw [log_cost hc, add_mul, mul_add]
  exact h

end Steps.Slope
