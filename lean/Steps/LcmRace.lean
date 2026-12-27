import Steps.Tandem

/-! The ordinary lcm of the progression has the same exceptional coordinate. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

def blockLcm (m r b : ℕ) := (range m).lcm (fun i => r+i*b)

lemma lcm_bounds {m r b : ℕ} (hr : r ∈ units b) (hm : 4*(b+1) ≤ m) :
    0 < blockLcm m r b ∧ cost m r b ∣ blockLcm m r b ∧
      blockLcm m r b ≤ cost m r b * (4^(top m r b).sqrt)^2 := by
  obtain ⟨ha,hl,hc⟩ := mem_units.mp hr
  have hb : 0 < b := by omega
  have hp : 0 < blockLcm m r b :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i _ => by dsimp;omega))
  have hi (i : ℕ) (h : i < m) : r+i*b ∣ blockLcm m r b :=
    Finset.dvd_lcm (f := fun i => r+i*b) (mem_range.mpr h)
  have hcov : Covers m r b (blockLcm m r b) :=
    fun i h _ _ hd => .inr (hd.trans (hi i h))
  refine ⟨hp,?_,?_⟩
  · apply prod_primes_dvd _ (fun _ h => (mem_pool.mp h).1.prime)
    exact fun _ h => pool_covered hm ha hb hc (by omega) hcov h
  have hs := weight_cover (k := 2) le_rfl ha m b
  rw [early_cost hm le_rfl ha hb hc (by omega)] at hs
  have ht : top m r b ≤ m^2 := by
    rw [top,Nat.sub_mul,one_mul]
    have hv := Nat.le_mul_of_pos_left b (by omega : 0 < m)
    nlinarith only [hl,Nat.sub_add_cancel hv,Nat.mul_le_mul_left m (by omega : b ≤ m)]
  obtain ⟨B,hB,hu,hv⟩ := small_carrier (top m r b).sqrt
  have hw := square_carrier (by omega) ha hc hs ht hv
  have hd : blockLcm m r b ∣ cost m r b*B^2 :=
    Finset.lcm_dvd (fun i h => hw i (mem_range.mp h))
  exact (Nat.le_of_dvd (Nat.mul_pos (cost_pos _ _ _) (by positivity)) hd).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))

lemma lcm_error {m r b : ℕ} (hr : r ∈ units b) (hm : 4*(b+1) ≤ m) :
    |Real.log (blockLcm m r b : ℝ)-Real.log (cost m r b : ℝ)| ≤
      (2*b*Real.log 4)*Real.sqrt m := by
  obtain ⟨hp,hd,hu⟩ := lcm_bounds hr hm
  have ha : (0:ℝ) < cost m r b := by exact_mod_cast cost_pos _ _ _
  have hb : (0:ℝ) < blockLcm m r b := by exact_mod_cast hp
  have h := Real.log_le_log ha (by exact_mod_cast Nat.le_of_dvd hp hd :
    (cost m r b:ℝ) ≤ blockLcm m r b)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have hh := Real.log_le_log hb (Nat.cast_le.mpr hu)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul
    (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_ofNat] at hh
  obtain ⟨hp',hl,_⟩ := mem_units.mp hr
  have ht : top m r b ≤ b^2*m := by
    rw [top,Nat.sub_mul,one_mul]
    have hv := Nat.le_mul_of_pos_left b (by omega : 0 < m)
    nlinarith only [hl,Nat.sub_add_cancel hv,Nat.mul_le_mul_right m
      (Nat.le_self_pow (by decide : 2 ≠ 0) b)]
  have hs : ((top m r b).sqrt:ℝ) ≤ b*Real.sqrt m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),sq ((top m r b).sqrt:ℝ)]
    exact_mod_cast (Nat.sqrt_le _).trans ht
  linarith only [hh,mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))]

noncomputable def lcmDev (i : ℕ × ℕ) :=
  center (rate i.1) (fun m => Real.log (blockLcm m i.2 i.1 : ℝ))

theorem both_coordinates {B : Finset ℕ} {z : ℕ × ℕ} (h : Signals B) (hz : z ∈ entries B)
    (s : Bool) : Together (entries B) deviation lcmDev z s := by
  refine (one_coordinate h hz s).nearby hz ?_
  intro i hi
  refine ⟨2*i.1*Real.log 4, mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)),?_⟩
  filter_upwards [eventually_ge_atTop (4*(i.1+1))] with m hm
  rw [lcmDev,deviation,center,center,logCost,sub_sub_sub_cancel_right]
  exact lcm_error (entered.mp hi).2 hm

end Steps.Slope.Race
