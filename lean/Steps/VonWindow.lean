import Steps.MinimumLog
import Mathlib.NumberTheory.VonMangoldt

/-! Summatory von Mangoldt windows and the lower bound in every class. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope Steps.Slope.Race
open scoped ArithmeticFunction.vonMangoldt

def psi (n : ℕ) := ∑ i ∈ Ico 1 (n+1), Λ i
def piece (b r j n : ℕ) :=
  ∑ i ∈ Ico 1 (n/j+1), if j*i ≡ r [MOD b] then Λ i else 0
def amount (b r n : ℕ) := ∑ j ∈ units b, piece b r j n
def centered (b r n : ℕ) := amount b r n - rate b / b * n

lemma psi_bounds (n : ℕ) : 0 ≤ psi n ∧ psi n ≤ Real.log 4 * n := by
  refine ⟨sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg,?_⟩
  obtain ⟨B,hB,hu,hv⟩ := small_carrier n
  have hl : psi n ≤ Real.log (B:ℝ) := by
    rw [psi,← ArithmeticFunction.vonMangoldt_sum]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro i hi
    obtain ⟨h,h'⟩ := mem_Ico.mp hi
    exact Nat.mem_divisors.mpr ⟨hv i h (by omega),hB.ne'⟩
  have hh := Real.log_le_log (by exact_mod_cast hB : 0 < (B:ℝ))
    (by exact_mod_cast hu : (B:ℝ) ≤ (4:ℝ)^n)
  rw [Real.log_pow,mul_comm] at hh
  exact hl.trans hh

lemma prime_to_piece (b r j m n : ℕ) (hm : b*m ≤ n) :
    theta b r j m ≤ piece b r j n := by
  rw [theta,mass,piece,← sum_filter]
  have h : primes b r j (b*m/j) ⊆
      (Ico 1 (n/j+1)).filter (fun i => j*i ≡ r [MOD b]) := by
    intro p hp
    obtain ⟨h0,h1,h2⟩ := mem_primes.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h0.pos,
      Nat.lt_succ_iff.mpr (h1.trans (Nat.div_le_div_right hm))⟩,h2⟩
  exact (sum_congr rfl (fun p hp =>
      (ArithmeticFunction.vonMangoldt_apply_prime (mem_primes.mp hp).1).symm)).le.trans
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))

lemma score_le {b r m k n : ℕ} (hr : r ∈ units b) (hm : 4*(b+1) ≤ m)
    (hk : 2 ≤ k) (hn : b*m ≤ n) : normalized b m k ≤ amount b r n := by
  refine (minimum_le_cost hr hm hk).trans ?_
  rw [split_log hr (by omega),amount]
  exact sum_le_sum fun j _ => prime_to_piece b r j m n hn

end

end Steps.Inverse
