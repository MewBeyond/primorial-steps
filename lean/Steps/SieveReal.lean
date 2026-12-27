import Steps.SieveScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Passing from fixed integer scales to arbitrary real exponent losses. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b H : ℕ} {γ δ : ℝ}

set_option exponentiation.threshold 60000

def gain (L : ℕ) := 1 / (2*((L:ℝ)+1))

lemma gain_pos (L : ℕ) : 0 < gain L := by unfold gain; positivity

lemma root_gain (h : Ready L m N) : (m:ℝ)^gain L ≤ Real.sqrt N := by
  have he : (m:ℝ) ≤ (N:ℝ)^(L+1) := by exact_mod_cast h.2.2.1
  refine (Real.rpow_le_rpow (by positivity) he (gain_pos L).le).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity),Real.sqrt_eq_rpow]
  congr 1
  unfold gain
  push_cast
  field_simp

lemma scale_exponent (h : Ready L m N) (he : 0 < γ) (hk : 12000 ≤ (L:ℝ)*γ) :
    ((N:ℝ)^12000) ≤ (m:ℝ)^γ := by
  have h₁ : (N:ℝ)^L ≤ m := by exact_mod_cast h.2.1
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (h.pos : 1 ≤ N)
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h₁ he.le)
  rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hn (by simpa using hk)

lemma admissible_height (h : Ready L m N) (hg : γ < 913/234)
    (hk : 12000 ≤ (L:ℝ)*(913-234*γ)) (hh : (H:ℝ) ≤ (m:ℝ)^γ) :
    N^12000*H^234 ≤ m^913 := by
  have hm : (0:ℝ) < m := by exact_mod_cast h.length
  have hv := scale_exponent h (show 0 < 913-234*γ by linarith) hk
  have hu : (N:ℝ)^12000*(H:ℝ)^234 ≤ (m:ℝ)^913 := by
    refine (mul_le_mul hv (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul_natCast hm.le,← Real.rpow_add hm,← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  exact_mod_cast hu

lemma scale_for (hg : γ < 913/234) :
    ∃ L : ℕ, 50000 ≤ L ∧ 12000 ≤ (L:ℝ)*(913-234*γ) := by
  have hp : 0 < 913-234*γ := by linarith
  obtain ⟨v,hv⟩ := exists_nat_gt (12000/(913-234*γ))
  exact ⟨v+50000,by omega,((div_lt_iff₀ hp).mp hv).le.trans
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) hp.le)⟩


end

end Steps.Sieve
