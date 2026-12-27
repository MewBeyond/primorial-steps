import Steps.SieveReal

/-! Power savings dominate the divisor count of any polynomially bounded common factor. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b H : ℕ} {γ δ : ℝ}
variable {A g : ℕ}

lemma fourth_limit (A L : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, m ≤ N^(L+1) →
    ∀ g : ℕ, 0 < g → g ≤ m^A → (g.divisors.card^2)^2 ≤ N := by
  let r := (L+1)*A
  obtain ⟨D,hD⟩ := Box.divisor_moment (2*2*(r+1))
  filter_upwards [eventually_ge_atTop D] with N hN
  intro m hm g hg he
  have hu : g ≤ N^r := by
    unfold r
    rw [pow_mul]
    exact he.trans (Nat.pow_le_pow_left hm A)
  have hv := (hD _ hg).trans (Nat.mul_le_mul hN hu)
  rw [pow_mul,pow_mul,← pow_succ'] at hv
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero r)).mp hv

lemma fourth_gain (hr : Ready L m N) (hd : (g.divisors.card^2)^2 ≤ N) :
    (g.divisors.card:ℝ) * (m:ℝ)^(gain L/2) ≤ Real.sqrt N := by
  have ht : (g.divisors.card:ℝ)^2 ≤ Real.sqrt N :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hd)
  have hm : ((m:ℝ)^(gain L/2))^2 ≤ Real.sqrt N := by
    rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact root_gain hr
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [mul_pow]
  exact (mul_le_mul ht hm (sq_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (by rw [← pow_two,Real.sq_sqrt (by positivity)])


end

end Steps.Sieve
