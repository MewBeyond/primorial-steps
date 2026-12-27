import Steps.SieveTail

/-! A finite progression estimate with the tail expressed only in terms of the exceptional set. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b d n R : ℕ}

def error (m a b : ℕ) : ℝ := |(number m a b : ℝ) - (m:ℝ)*density b|

lemma basic_error (hR : 0 < R) (ha : 0 < a) (hc : a.Coprime b)
    (hr : Box.Rate m N) (ht : top m a b ≤ m^4) :
    error m a b ≤ (largeRoots m R a b).card * Real.sqrt N + R + (m:ℝ)/R := by
  have he : |(m:ℝ)*mass b R - (m:ℝ)*density b| ≤ (m:ℝ)/R := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg m),abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (mass_error b hR) (Nat.cast_nonneg m)).trans_eq (by ring)
  refine (abs_sub_le _ ((m:ℝ)*mass b R) _).trans (add_le_add ?_ he)
  exact (abs_sub_le _ (∑ i ∈ range m, cut R (a+i*b)) _).trans
    (add_le_add (total_tail R ha hr ht) (short_error m R hc))

lemma cut_price (hn : 0 < N) (hm : N^2 ≤ m) :
    0 < m/N ∧ ((m/N:ℕ):ℝ)*N ≤ m ∧ (m:ℝ)/((m/N:ℕ):ℝ)*N ≤ 2*(m:ℝ) := by
  have hr := Nat.div_pos ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hm) hn
  have hi : m ≤ 2*(m/N)*N := by
    have hu := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (m/N))
    exact hu.le.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨hr,by exact_mod_cast Nat.div_mul_le_self _ _,?_⟩
  have hp : (0:ℝ) < ((m/N:ℕ):ℝ) := by exact_mod_cast hr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hp).mpr
  have hs : (N:ℝ)^2 ≤ m := by exact_mod_cast hm
  have hb : (m:ℝ) ≤ 2*((m/N:ℕ):ℝ)*N := by exact_mod_cast hi
  calc
    _ ≤ 2*((m/N:ℕ):ℝ)*N*N := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = 2*((m/N:ℕ):ℝ)*N^2 := by ring
    _ ≤ 2*((m/N:ℕ):ℝ)*m := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring


end

end Steps.Sieve
