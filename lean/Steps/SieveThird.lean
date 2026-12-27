import Steps.PrimeInput
import Steps.LawProved

/-! The qualitative fixed-modulus theorem supplies the local prime test at all sufficiently large lengths. -/

namespace Steps.Sieve

open Finset Filter
open scoped Classical BigOperators

noncomputable section

open Steps.Slope

set_option exponentiation.threshold 4096

lemma class_equal {r : ℕ} (hr : r = 1 ∨ r = 2) (n : ℕ) :
    classPrimes r n = primes 3 r 1 n := by
  ext p
  rw [mem_primes,classPrimes,mem_filter,mem_range,one_mul,Nat.ModEq,Nat.mod_eq_of_lt
    (show r < 3 by omega)]
  simp only [Nat.lt_succ_iff]
  tauto

lemma third_test (h : Law 3) : ∀ᶠ m : ℕ in atTop, PrimeTest m := by
  obtain ⟨M,hm⟩ := h (1/1600) (by norm_num)
  have hphi : phi 3 = 2 := by
    rw [phi,units_card, Nat.totient_prime (by decide : Nat.Prime 3)]
    norm_num
  have hh (n : ℕ) (hn : M+1 ≤ n) (r : ℕ) (hr : r=1 ∨ r=2) :
      2 ^ (360 * n) ≤ classProduct r n ^ 500 ∧ classProduct r n ^ 500 ≤ 2 ^ (361 * n) := by
    have ht := hm n (by omega) r (by rcases hr with rfl|rfl <;> decide)
    rw [hphi,← class_equal hr,mass] at ht
    apply small_sandwich (by omega)
    rw [abs_le] at ht ⊢
    constructor <;> linarith
  filter_upwards [eventually_ge_atTop (M+4)] with m hp
  intro r hr
  exact ⟨(hh _ (by omega) _ hr).2,(hh _ (by omega) _ hr).1,(hh _ (by omega) _ hr).1⟩

theorem eventual_test : ∀ᶠ m : ℕ in atTop, PrimeTest m := third_test (PrimeLaw.fixed (by decide))


end

end Steps.Sieve
