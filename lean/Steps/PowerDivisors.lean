import Steps.PairGenerator

/-! A strict unbounded improvement over the size of the argument.
The whole supply argument is internal to the proof. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid

theorem prime_input {F : ℤ[X]} (hd : 2 ≤ F.natDegree) (hf : Reduced F) :
    PrimeInput F := by
  obtain ⟨T,ht,L,hL,h⟩ := pair_generator hd hf
  intro R hR
  obtain ⟨A,hA⟩ := schur_block ht (L*R).natAbs.primeFactors
  refine ⟨A,?_⟩
  filter_upwards [hA] with n hn
  obtain ⟨s,hs,hp⟩ := hn
  refine ⟨s,hs,fun p h' => ?_⟩
  obtain ⟨hi,hl,he,x,hx⟩ := hp p h'
  have hv : IsCoprime (L*R) (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_comm,
      hi.coprime_iff_not_dvd]
    exact fun e => he (mem_primeFactors.mpr ⟨hi,e,Int.natAbs_ne_zero.mpr (mul_ne_zero hL hR)⟩)
  exact ⟨h p hi hv.of_mul_left_left x hx,hl,hv.of_mul_left_right⟩

theorem value_stream {F : ℤ[X]} {k m : ℕ} (a : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (hd : 2 ≤ F.natDegree) (hf : Reduced F) :
    Values F k (fun x => x ≡ a [MOD m]) :=
  large_values a hk hm hd hf (prime_input hd hf)

theorem power_divisors {F : ℤ[X]} {k m : ℕ} (a : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (hd : 2 ≤ F.natDegree) (hf : Reduced F) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℕ, ∃ x D : ℕ, T < x ∧ x ≡ a [MOD m] ∧
      F.eval (x:ℤ) ≠ 0 ∧ (D:ℤ)^k ∣ F.eval (x:ℤ) ∧
      Real.exp (c*Real.log x / Real.log (Real.log x))*x ≤ (D:ℝ)^k := by
  simpa only [root_iff,Nat.cast_pow,gain] using (value_stream a hk hm hd hf).enhanced

end Steps.Factors
