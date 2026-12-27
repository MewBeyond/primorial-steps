import Steps.SieveError

/-! A common squarefree asymptotic for the initial-segment and arbitrary-start criteria. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b d n R : ℕ}

set_option exponentiation.threshold 1024

lemma from_roots {C : ℕ} (hn : 0 < N) (hm : N^2 ≤ m)
    (ha : 0 < a) (hc : a.Coprime b)
    (hr : Box.Rate m N) (ht : top m a b ≤ m^4)
    (he : (largeRoots m (m/N) a b).card*N ≤ C*m) :
    error m a b * Real.sqrt N ≤ ((C:ℝ)+3)*m := by
  obtain ⟨hp,hl,hu⟩ := cut_price hn hm
  have hs : Real.sqrt N ≤ (N:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) N⟩
  have h₁ := (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ ((m/N:ℕ):ℝ))).trans hl
  have h₂ := (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ (m:ℝ)/((m/N:ℕ):ℝ))).trans hu
  have h₃ : ((largeRoots m (m/N) a b).card:ℝ)*N ≤ (C:ℝ)*m := by exact_mod_cast he
  refine (mul_le_mul_of_nonneg_right (basic_error hp ha hc hr ht) (Real.sqrt_nonneg _)).trans ?_
  rw [add_mul,add_mul,mul_assoc,← pow_two,Real.sq_sqrt (by positivity)]
  linarith

theorem general {L : ℕ} (hn : Nat.factorial 10 ≤ N)
    (hm : N^500 ≤ m) (hu : m ≤ N^(L+1))
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hr : Box.Rate m N) (hh : N^500*(top m a b)^13 ≤ m^43) :
    error m a b * Real.sqrt N ≤ ((Box.cost L:ℝ)+3)*m := by
  have hn' : 0 < N := lt_of_lt_of_le (by decide) hn
  exact from_roots hn' ((Nat.pow_le_pow_right hn' (by decide)).trans hm) ha hc hr
    (Box.low_top ((Nat.pow_pos hn').trans_le hm) hn' hh)
    (Box.arbitrary_start hn hm hu hb hc hr hh)

theorem initial {L : ℕ} (hn : Nat.factorial 10 ≤ N)
    (hm : N^2 ≤ m) (hu : m ≤ N^(L+1)) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (ht : top m a b ≤ m*b)
    (hr : Box.Rate m N) (hz : N^180*b^13 ≤ m^30) :
    error m a b * Real.sqrt N ≤ ((Box.cost L:ℝ)+3)*m := by
  have hn' : 0 < N := lt_of_lt_of_le (by decide) hn
  exact from_roots hn' hm ha hc hr
    (Box.z_height hn' ((Nat.pow_pos hn').trans_le hm) hz ht)
    (Box.initial hn hm hu hb hc ht hr hz)


end

end Steps.Sieve
