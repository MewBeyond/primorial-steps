import Steps.SieveReal
import Steps.SieveCommonCost
import Steps.CurvePinned

/-! An explicit positive margin beyond 29/39 for initial segments. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b g X : ℕ} {α β γ δ : ℝ}

set_option exponentiation.threshold 60000

def Prepared (L m N : ℕ) := Ready L m N ∧ Curve.Equipment L Curve.tall N ∧ 2^580 ≤ N

lemma prepared (hL : 0 < L) : ∀ᶠ m : ℕ in atTop, Prepared L m (pIndex L m) := by
  have ht := pIndex_limit hL
  filter_upwards [ready hL,ht.eventually (Curve.equip L Curve.tall),
    ht.eventually (eventually_ge_atTop (2^580))] with m h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma Prepared.bound (h : Prepared L m N) (hL : 50000 ≤ L)
    (ha : a ≤ b) (hb : 0 < b) (hc : a.Coprime b) (hz : b^10 ≤ N*m^29) :
    top m a b ≤ m^4 ∧ (largeRoots m (m/N) a b).card*N ≤ Box.cost L*m := by
  have h₀ := h.1.lower hL
  have hn := (Nat.le_self_pow (by decide : 50000 ≠ 0) N).trans h₀
  have hm : 0 < m := h.1.length
  have ht : top m a b ≤ m*b := by
    unfold top
    conv_rhs => rw [show m=m-1+1 from (Nat.sub_add_cancel hm).symm,add_mul,one_mul,add_comm]
    exact Nat.add_le_add_right ha _
  exact ⟨Curve.cap_height hn hz ht,Curve.pinned_count h.2.1 h.2.2 h₀ h.1.2.2.1
    hb hc ht h.1.2.2.2 hz⟩

lemma index_margin (h : Ready L m N) (hh : (b:ℝ) ≤ (m:ℝ)^γ)
    (hγ : γ*10 ≤ 29+1/((L:ℝ)+1)) : b^10 ≤ N*m^29 := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (h.length : 1 ≤ m)
  have hp : (0:ℝ) < m := by linarith
  have hv : (m:ℝ)^(1/((L:ℝ)+1)) ≤ N := by
    have hu : (m:ℝ) ≤ (N:ℝ)^(L+1) := by exact_mod_cast h.2.2.1
    refine (Real.rpow_le_rpow hp.le hu (by positivity : (0:ℝ) ≤ 1/((L:ℝ)+1))).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity),Nat.cast_add,Nat.cast_one,
      mul_one_div_cancel (by positivity : (L:ℝ)+1 ≠ 0),Real.rpow_one]
  have hx : (b:ℝ)^10 ≤ (N:ℝ)*(m:ℝ)^29 := by
    refine (pow_le_pow_left₀ (by positivity) hh 10).trans ?_
    rw [← Real.rpow_mul_natCast hp.le,Nat.cast_ofNat]
    refine (Real.rpow_le_rpow_of_exponent_le hm hγ).trans ?_
    rw [Real.rpow_add hp,mul_comm,Real.rpow_ofNat]
    exact mul_le_mul_of_nonneg_right hv (by positivity)
  exact_mod_cast hx

lemma initial_step (h : Ready 50000 m N) (hh : (b:ℝ) ≤ (m:ℝ)^(145003/50001:ℝ)) :
    b^10 ≤ N*m^29 :=
  index_margin h hh (by norm_num)


end

end Steps.Sieve
