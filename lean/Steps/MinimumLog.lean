import Steps.Choice
import Steps.Main
import Steps.LcmRace
import Steps.Moment

/-! The normalized minimum is below every representative cost.
    At level one the lower bound is exact without a prime number theorem. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope Steps.Slope.Race

def leastStep (b m k : ℕ) := sInf (allowed {b} m k false)

def normalized (b m k : ℕ) :=
  (Real.log (leastStep b m k : ℝ) - Real.log b) / k

def OrderOK (κ : ℕ → ℕ → ℕ) := ∀ b m, 2 ≤ κ b m

def difference (κ : ℕ → ℕ → ℕ) (b m : ℕ) := normalized b m (κ b m) - rate b * m

def loss (κ : ℕ → ℕ → ℕ) (b m : ℕ) := max 0 (-difference κ b m)

lemma cost_allowed {b r k m : ℕ} (hr : r ∈ units b) (hm : 4*(b+1) ≤ m) (hk : 2 ≤ k) :
    cost m r b ^ k * b ∈ allowed {b} m k false := by
  obtain ⟨ha,hl,hc⟩ := mem_units.mp hr
  have hb : 0 < b := by omega
  have hh := (shape_least (k:=k) (by omega : 2 ≤ m) ha hc).1
  rw [early_cost hm hk ha hb hc (by omega)] at hh
  exact ⟨r,b,_,ha,hb,rfl,hc,hh.1,rfl,hh.2,within_low hm (by omega) false⟩

lemma exact_minimum {b k m : ℕ} (hb : 0 < b) (hm : 4*(b+1) ≤ m) (hk : 2 ≤ k) :
    IsLeast (allowed {b} m k false) (leastStep b m k) := by
  have h : (allowed {b} m k false).Nonempty := ⟨_,cost_allowed (one_unit hb) hm hk⟩
  exact ⟨Nat.sInf_mem h,fun _ ht => Nat.sInf_le ht⟩

lemma log_cost_step {m r b k : ℕ} (hb : 0 < b) (hk : 2 ≤ k) :
    (Real.log (↑(cost m r b ^ k * b) : ℝ) - Real.log b) / k =
      Real.log (cost m r b : ℝ) := by
  have hp := cost_pos m r b
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,add_sub_cancel_right,mul_div_cancel_left₀ _ hk']

theorem minimum_le_cost {b r m k : ℕ} (hr : r ∈ units b)
    (hm : 4*(b+1) ≤ m) (hk : 2 ≤ k) :
    normalized b m k ≤ Real.log (cost m r b : ℝ) := by
  have hb : 0 < b := (mem_units.mp hr).1.trans_le (mem_units.mp hr).2.1
  have h := exact_minimum hb hm hk
  obtain ⟨_,_,_,_,hb',_,_,hg,he,_⟩ := h.1
  have hd : 0 < leastStep b m k := he.symm ▸ Nat.mul_pos hg hb'
  have hl := Real.log_le_log (show 0 < (leastStep b m k : ℝ) by exact_mod_cast hd)
    (Nat.cast_le.mpr (h.2 (cost_allowed hr hm hk)))
  rw [normalized,← log_cost_step (k:=k) hb hk]
  exact div_le_div_of_nonneg_right (sub_le_sub hl le_rfl) (by positivity)

lemma one_rate : rate 1 = 1 := by
  have h : units 1 = {1} := by decide +kernel
  simp [rate,phi,h]

theorem exact_first {m k : ℕ} (hm : 8 ≤ m) (hk : 2 ≤ k) :
    normalized 1 m k = Real.log (cost m 1 1 : ℝ) := by
  refine le_antisymm (minimum_le_cost (one_unit (by decide)) hm hk) ?_
  have hf : LowFits k m (leastStep 1 m k) := by
    obtain ⟨a,b,g,ha,hb,hba,hc,hg,he,hp,hh⟩ :=
      (exact_minimum (b:=1) (by decide) hm hk).1
    rw [he]
    refine ⟨Nat.mul_pos hg hb,g*a,Nat.mul_pos hg ha,hp,?_⟩
    rw [ReducedCap,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one,
      Nat.mul_div_cancel_left a hg,Nat.mul_div_cancel_left b hg]
    exact hh.resolve_right (by decide)
  have hd := (low_minimum hk (by omega : 4 ≤ m)).2 hf
  have hv : cost m 1 1 ∣ primorial m := by
    apply prod_primes_dvd _ (fun _ h => (mem_pool.mp h).1.prime)
    intro p hp
    obtain ⟨h,j,hj,ht,_⟩ := mem_pool.mp hp
    apply prime_dvd_primorial h
    have h1 := Nat.le_mul_of_pos_left p (mem_units.mp hj).1
    simp [top] at ht
    omega
  have hl : cost m 1 1 ^ k * 1 ≤ leastStep 1 m k := by
    rw [mul_one]
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd (primorial_pos m) hv) k).trans hd
  have hp := cost_pos m 1 1
  rw [normalized,← log_cost_step (k:=k) (by decide : 0 < 1) hk]
  exact div_le_div_of_nonneg_right
    (sub_le_sub (Real.log_le_log (by positivity) (Nat.cast_le.mpr hl)) le_rfl) (by positivity)

end

end Steps.Inverse
