import Steps.VonWindow

/-! A uniform square-root bound for the prime powers discarded in a progression. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse Steps.Slope Steps.Slope.Race Finset
open scoped ArithmeticFunction.vonMangoldt

lemma psi_le_lcm {n : ℕ} (hn : 8 ≤ n) :
    psi n ≤ Real.log (blockLcm n 1 1 : ℝ) := by
  have hp := (lcm_bounds (one_unit (by decide : 0 < 1)) hn).1
  rw [psi,← ArithmeticFunction.vonMangoldt_sum]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro i hi
  obtain ⟨h,h'⟩ := mem_Ico.mp hi
  apply Nat.mem_divisors.mpr
  refine ⟨?_,hp.ne'⟩
  have hv : i = 1 + (i-1)*1 := by omega
  have hd : 1 + (i-1)*1 ∣ blockLcm n 1 1 :=
    dvd_lcm (f:=fun s : ℕ => 1+s*1) (mem_range.mpr (by omega : i-1 < n))
  exact hv.symm ▸ hd

lemma prime_only (q r n : ℕ) :
    mass (primes q r 1 n) =
      ∑ i ∈ Ico 1 (n+1), if i.Prime ∧ i ≡ r [MOD q] then Λ i else 0 := by
  rw [← sum_filter]
  have he : (Ico 1 (n+1)).filter (fun i => i.Prime ∧ i ≡ r [MOD q]) = primes q r 1 n := by
    ext i
    rw [mem_filter,mem_Ico,mem_primes,one_mul]
    exact ⟨fun h => ⟨h.2.1,by omega,h.2.2⟩,fun h => ⟨⟨h.1.pos,by omega⟩,h.1,h.2.2⟩⟩
  rw [he]
  exact sum_congr rfl fun i hi =>
    (ArithmeticFunction.vonMangoldt_apply_prime (mem_primes.mp hi).1).symm

lemma discard (q r : ℕ) {n : ℕ} (hn : 8 ≤ n) :
    piece q r 1 n - mass (primes q r 1 n) ≤ psi n - Real.log (cost n 1 1 : ℝ) := by
  have h : units 1 = {1} := by decide +kernel
  rw [split_log (one_unit (by decide)) (by omega),h,sum_singleton,theta,one_mul,Nat.div_one,
    prime_only,prime_only,piece,Nat.div_one,psi,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have hu : i ≡ 1 [MOD 1] := by simp [Nat.ModEq,Nat.mod_one]
  by_cases hp : i.Prime
  · simp [hp,hu]
  · simp only [one_mul,hp,false_and,if_false,sub_zero]
    split
    · exact le_rfl
    exact ArithmeticFunction.vonMangoldt_nonneg

lemma power_gap (q r : ℕ) {n : ℕ} (hn : 8 ≤ n) :
    |mass (primes q r 1 n) - piece q r 1 n| ≤ (2*Real.log 4)*Real.sqrt n := by
  have h1 : mass (primes q r 1 n) ≤ piece q r 1 n := by
    rw [prime_only,piece,Nat.div_one]
    refine sum_le_sum fun i _ => ?_
    by_cases hp : i.Prime
    · simp [hp]
    simp only [hp,false_and,if_false,one_mul]
    split
    · exact ArithmeticFunction.vonMangoldt_nonneg
    exact le_rfl
  rw [abs_of_nonpos (sub_nonpos.mpr h1),neg_sub]
  have h := lcm_error (one_unit (by decide : 0 < 1)) hn
  rw [Nat.cast_one,mul_one] at h
  exact (discard q r hn).trans ((sub_le_sub (psi_le_lcm hn) le_rfl).trans
    ((le_abs_self _).trans h))

end

end Steps.Contour
