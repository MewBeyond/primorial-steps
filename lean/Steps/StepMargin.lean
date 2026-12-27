import Steps.Contest
import Steps.Choice

/-! Passing from fluctuations of prime products to the actual common differences. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

def stepAt (i : ℕ × ℕ) (m k : ℕ) := cost m i.2 i.1 ^ k * i.1

lemma entry_pos {B : Finset ℕ} {i : ℕ × ℕ} (hi : i ∈ entries B) : 0 < i.1 := by
  obtain ⟨h,hh,_⟩ := mem_units.mp (entered.mp hi).2
  exact h.trans_le hh

lemma step_pos {B : Finset ℕ} {i : ℕ × ℕ} (hi : i ∈ entries B) (m k : ℕ) :
    0 < stepAt i m k := Nat.mul_pos (Nat.pow_pos (cost_pos _ _ _)) (entry_pos hi)

lemma step_log {B : Finset ℕ} {i : ℕ × ℕ} (hi : i ∈ entries B) (m k : ℕ) :
    Real.log (stepAt i m k : ℝ) = k*logCost i m + Real.log i.1 := by
  have hb := entry_pos hi
  have hc := cost_pos m i.2 i.1
  rw [stepAt,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,logCost]

def StepMargin (B : Finset ℕ) (z : ℕ × ℕ) (s : Bool) (A : ℝ) (m : ℕ) : Prop :=
  ∀ k ≥ 2, ∀ i ∈ entries B, i ≠ z →
    k*(A * Real.sqrt m) < sign s *
      (Real.log (stepAt i m k : ℝ) - Real.log (stepAt z m k : ℝ))

lemma log_loss {B : Finset ℕ} {i z : ℕ × ℕ}
    (hi : i ∈ entries B) (hz : z ∈ entries B) (s : Bool) :
    -(∑ b ∈ B, Real.log (b:ℝ)) ≤ sign s * (Real.log i.1 - Real.log z.1) := by
  have hh (b : ℕ) (hb : b ∈ B) : Real.log b ≤ ∑ d ∈ B, Real.log (d:ℝ) :=
    single_le_sum (f := fun d : ℕ => Real.log d) (fun d _ => Real.log_natCast_nonneg d) hb
  have hu := hh _ (entered.mp hi).1
  have hv := hh _ (entered.mp hz).1
  cases s <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;>
    linarith only [hu,hv,Real.log_natCast_nonneg i.1,Real.log_natCast_nonneg z.1]

lemma upgrade {B : Finset ℕ} {m : ℕ} {A : ℝ} {z : ℕ × ℕ} {s : Bool}
    (hm : 1 ≤ m) (hz : z ∈ entries B)
    (h : Margin B z s (A + ∑ b ∈ B, Real.log (b:ℝ)) m) :
    StepMargin B z s A m := by
  intro k hk i hi hne
  let U := ∑ b ∈ B, Real.log (b:ℝ)
  have hu : 0 ≤ U := sum_nonneg fun b _ => Real.log_natCast_nonneg b
  have hs : 1 ≤ Real.sqrt m := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num;exact_mod_cast hm)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hl : U ≤ k * (U * Real.sqrt m) :=
    le_trans (le_mul_of_one_le_right hu hs) (le_mul_of_one_le_left (by positivity) hk')
  have ht := mul_lt_mul_of_pos_left (h i hi hne) (by positivity : (0:ℝ) < k)
  rw [step_log hi,step_log hz]
  linarith only [ht,hl,log_loss hi hz s]

theorem all_orders {B : Finset ℕ} {ρ A : ℝ} {z : ℕ × ℕ}
    (he : Same B ρ) (h : Signals B) (hz : z ∈ entries B)
    (s : Bool) (hA : 0 ≤ A) : Thick (StepMargin B z s A) := by
  have hu : 0 ≤ ∑ b ∈ B, Real.log (b:ℝ) := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  apply (every_residue he h hz s (add_nonneg hA hu)).mono
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact upgrade hm hz

lemma cheaper {B : Finset ℕ} {z : ℕ × ℕ} {m k : ℕ} {A : ℝ}
    (hz : z ∈ entries B) (hA : 0 ≤ A) (h : StepMargin B z true A m)
    (hk : 2 ≤ k) : ∀ i ∈ entries B, i ≠ z → stepAt z m k < stepAt i m k := by
  intro i hi hn
  have hc := h k hk i hi hn
  rw [sign,if_pos rfl,one_mul] at hc
  have hh := sub_pos.mp (lt_of_le_of_lt (by positivity) hc)
  have hr := (Real.log_lt_log_iff (by exact_mod_cast step_pos hz m k)
    (by exact_mod_cast step_pos hi m k)).mp hh
  exact_mod_cast hr

end Steps.Slope.Race
