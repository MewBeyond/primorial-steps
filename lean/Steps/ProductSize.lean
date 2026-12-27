import Steps.SavedValues

/-! Many distinct prime divisors in a block high above its length. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid

lemma size_exponents {T d A m L P : ℕ} (ht : 1 < T) (hl : L ≤ T) (hp : P ≤ (T^A)^m)
    (hb : (T^(2*d+3))^T ≤ (T.factorial^2*P)^d * L^T) :
    T < A*d*m := by
  have hs := hb.trans (Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.pow_le_pow_left (factorial_le_pow T) _) hp) _) (Nat.pow_le_pow_left hl _))
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_add] at hs
  have hg := (pow_le_pow_iff_right₀ ht).mp hs
  nlinarith only [hg,ht]

theorem many_primes {F : ℤ[X]} {x : ℤ} {T E : ℕ} (ht : 1 < T)
    (hl : F.leadingCoeff.natAbs ≤ T) (hv : ∀ i ∈ range T,
      T^(2*F.natDegree+3) ≤ (F.eval (x+i)).natAbs ∧ (F.eval (x+i)).natAbs ≤ T^E) :
    T < E*F.natDegree*(∏ i ∈ range T,(F.eval (x+i)).natAbs).primeFactors.card := by
  have h₁ := show 0 < T by omega
  have hn : F.leadingCoeff.natAbs ≠ 0 := by
    intro hz
    have hf := not_not.mp (mt leadingCoeff_ne_zero.mpr
      (not_not.mpr (Int.natAbs_eq_zero.mp hz)))
    have h := (hv 0 (mem_range.mpr h₁)).1
    rw [hf,eval_zero,Int.natAbs_zero] at h
    exact (Nat.not_le.mpr (pow_pos h₁ _)) h
  obtain ⟨P,hp,hb,hd⟩ := saved_product F x (V := T^E) h₁ (fun i hi =>
    ⟨(pow_pos h₁ _).trans_le (hv i hi).1,(hv i hi).2⟩)
  refine size_exponents ht hl hb (le_trans ?_ (Nat.le_of_dvd (by
    have h' := factorial_pos T
    positivity) hd))
  have h := prod_le_prod (s := range T) (fun _ _ => Nat.zero_le _)
    (fun i hi => (hv i hi).1)
  rwa [prod_const,card_range] at h

end Steps.Factors
