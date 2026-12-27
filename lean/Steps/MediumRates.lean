import Steps.InitialRates

/-! Explicit comparison at any modulus admitting a logarithm-squared prime gap. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


lemma root_lo {b : ℕ} (hb : 512 ≤ b) :
    22 ≤ Real.sqrt b ∧ 9 * Real.log 2 ≤ Real.log b := by
  have hb' : (512:ℝ) ≤ b := by exact_mod_cast hb
  constructor
  · exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hh := Real.log_le_log (by positivity) (show (2:ℝ)^9 ≤ b by linarith)
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh

lemma root_gain {b : ℕ} (hb : 512 ≤ b) (hn : ¬ b.Prime) :
    Real.log b / 2 - Real.log 2 ≤ Real.sqrt b * (rate b - harm b) := by
  have hj : 2 ≤ b.sqrt := Nat.le_sqrt.mpr (by omega)
  have hz : (b.sqrt:ℝ) ≤ Real.sqrt b :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr
      (by rw [sq];exact_mod_cast Nat.sqrt_le b)
  have hh : Real.sqrt b < (b.sqrt:ℝ)+1 :=
    (Real.sqrt_lt (by positivity) (by positivity)).mpr
      (by rw [sq];exact_mod_cast Nat.lt_succ_sqrt b)
  have hy := Real.log_le_log (by positivity) hh.le
  rw [Real.log_sqrt (by positivity)] at hy
  have ht := (harm_logs (n := b.sqrt) (by omega)).1
  rw [Real.log_div (by positivity) (by norm_num)] at ht
  have hl := mul_le_mul_of_nonneg_right (show (b.sqrt:ℝ)-1 ≤ Real.sqrt b by linarith)
    (le_trans (by positivity) (avg_bounds hj).1)
  have hm := sqrt_gain (j := b.sqrt) (by omega : 2 ≤ b) hn
    (by rw [sq];exact Nat.lt_succ_sqrt b)
  have hu := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hm) (Real.sqrt_nonneg b)
  linarith only [hy,ht,hl,hu,avg_times hj]

lemma root_logs {b : ℕ} (hb : 512 ≤ b) :
    0 < Real.log b ∧ Real.log b ≤ 3 / 10 * Real.sqrt b := by
  obtain ⟨hz,hl⟩ := root_lo hb
  have hh : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ht := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt b / 2^4 by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_sqrt (by positivity),
     Real.log_pow] at ht
  push_cast at ht
  exact ⟨by linarith only [hl, Real.log_two_gt_d9],
    by linarith only [hz,ht, Real.log_two_lt_d9]⟩

lemma tax {b : ℕ} {D : ℝ} (hb : 2 ≤ b) (hD : 0 < D) (hz : D+1 ≤ Real.sqrt b) :
    Real.sqrt b * (Real.log b / ((b:ℝ)-1)) ≤ Real.log b / D := by
  have he := Real.sq_sqrt (show 0 ≤ (b:ℝ) by positivity)
  have hh : D * Real.sqrt b ≤ (b:ℝ)-1 := by nlinarith
  rw [← mul_div_assoc,div_le_div_iff₀ (sub_pos.mpr (two_cast hb)) hD]
  have ht := mul_le_mul_of_nonneg_left hh (Real.log_natCast_nonneg b)
  linarith only [ht]

lemma comparison_scale {b q : ℕ} (hb : 2 ≤ b) (hq : q.Prime) (h : b ≤ q) :
    Real.sqrt b * (rate q - harm b) ≤
    ((q:ℝ)-b) / Real.sqrt b + Real.sqrt b * (Real.log b / ((b:ℝ)-1)) := by
  have hh : (0:ℝ) < b := by positivity
  have he : Real.sqrt b * (((q:ℝ)-b)/b) = ((q:ℝ)-b) / Real.sqrt b := by
    have hz := Real.sq_sqrt hh.le
    rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
    linarith only [congrArg (fun x : ℝ => x*((q:ℝ)-b)) hz]
  rw [← he,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [prime_upper hb hq h]) (Real.sqrt_nonneg _)

theorem beat_log_square {b q : ℕ} (hb : 512 ≤ b) (hn : ¬ b.Prime)
    (hq : q.Prime) (h : b ≤ q) (hg : (q:ℝ)-b ≤ (Real.log b)^2) :
    rate q < rate b := by
  obtain ⟨hz,hh⟩ := root_lo hb
  obtain ⟨hl,hz'⟩ := root_logs hb
  have h₂ : 2 ≤ b := by omega
  have ht := tax (D := 20) h₂ (by norm_num) (by linarith)
  have he := comparison_scale h₂ hq h
  have hs : ((q:ℝ)-b) / Real.sqrt b ≤ 3/10 * Real.log b := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [hg,mul_le_mul_of_nonneg_left hz' hl.le]
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg (b:ℝ))
  linarith only [he,hs,ht,hh,hl,root_gain hb hn]

end Steps.Slope
