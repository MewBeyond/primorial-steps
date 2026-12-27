import Steps.SieveCommonTail
import Steps.SieveJoined
import Steps.SieveFinal

/-! An exact finite error bound for arbitrary squarefree common factors. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b g d e n R : ℕ}

def commonDensity (b g : ℕ) := density (g*b)*factor b g

def commonError (m a b g : ℕ) :=
  |(number m (g*a) (g*b):ℝ) - (m:ℝ)*commonDensity b g|

lemma common_lower (b : ℕ) (hg : Squarefree g) :
    1/4 ≤ commonDensity b g * g.divisors.card := by
  rw [commonDensity,mul_assoc,mul_comm (factor b g)]
  exact (mul_one (1/4:ℝ)).symm.le.trans (mul_le_mul (density_bounds _).1
    (factor_bounds b hg).2.2 zero_le_one (by linarith [(density_bounds (g*b)).1]))

lemma common_basic (hR : 0 < R) (ha : 0 < a) (hc : a.Coprime b)
    (hg : Squarefree g) (hr : Box.Rate m N) (ht : top m a b ≤ m^4) :
    commonError m a b g ≤ (largeRoots m R a b).card * Real.sqrt N +
      (R:ℝ)*g.divisors.card + (m:ℝ)/R := by
  have he : |(m:ℝ)*(mass (g*b) R * factor b g) - (m:ℝ)*commonDensity b g| ≤ (m:ℝ)/R := by
    obtain ⟨hf,hu,_⟩ := factor_bounds b hg
    rw [commonDensity,← mul_sub,← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg m),
      abs_mul,abs_of_nonneg hf,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (mass_error (g*b) hR) hu hf (by positivity)) (Nat.cast_nonneg m)).trans_eq
      (by ring)
  refine (abs_sub_le _ ((m:ℝ)*(mass (g*b) R * factor b g)) _).trans (add_le_add ?_ he)
  exact (abs_sub_le _ (∑ i ∈ range m, reduced_cut g R (a+i*b)) _).trans
    (add_le_add (common_tail R ha hg hr ht) (reduced_error m R (Nat.pos_of_ne_zero hg.ne_zero) hc))

set_option exponentiation.threshold 1024

theorem common_from_roots {C : ℕ} (hn : 0 < N) (hm : N^2 ≤ m)
    (ha : 0 < a) (hc : a.Coprime b) (hr : Box.Rate m N) (ht : top m a b ≤ m^4)
    (hg : Squarefree g) (hd : g.divisors.card^2 ≤ N)
    (he : (largeRoots m (m/N) a b).card*N ≤ C*m) :
    commonError m a b g * Real.sqrt N ≤ ((C:ℝ)+3)*m := by
  obtain ⟨hp,hl,hi⟩ := cut_price hn hm
  have hs : Real.sqrt N ≤ (N:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) N⟩
  have hv : (g.divisors.card:ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hd)
  have h₁ : ((m/N:ℕ):ℝ)*g.divisors.card*Real.sqrt N ≤ m := by
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _)) (by positivity)) ?_
    rw [← pow_two,Real.sq_sqrt (by positivity)]
    exact hl
  have h₂ := (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ (m:ℝ)/((m/N:ℕ):ℝ))).trans hi
  have h₃ : ((largeRoots m (m/N) a b).card:ℝ)*N ≤ (C:ℝ)*m :=
    by exact_mod_cast he
  refine (mul_le_mul_of_nonneg_right (common_basic hp ha hc hg hr ht)
    (Real.sqrt_nonneg _)).trans ?_
  rw [add_mul,add_mul,mul_assoc,← pow_two,Real.sq_sqrt (by positivity)]
  linarith

theorem common_estimate {L : ℕ} (hn : Nat.factorial 10 ≤ N)
    (hm : N^500 ≤ m) (hu : m ≤ N^(L+1))
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hr : Box.Rate m N) (hh : N^500*(top m a b)^13 ≤ m^43)
    (hg : Squarefree g) (hd : g.divisors.card^2 ≤ N) :
    commonError m a b g * Real.sqrt N ≤ ((Box.cost L:ℝ)+3)*m := by
  have hn' : 0 < N := lt_of_lt_of_le (by decide) hn
  exact common_from_roots hn' ((Nat.pow_le_pow_right hn' (by decide)).trans hm) ha hc hr
    (Box.low_top ((Nat.pow_pos hn').trans_le hm) hn' hh) hg hd
    (Box.arbitrary_start hn hm hu hb hc hr hh)

end

end Steps.Sieve
