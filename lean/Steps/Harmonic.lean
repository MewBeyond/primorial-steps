import Steps.Race
import Mathlib.Tactic.FieldSimp

/-! Harmonic increments and the decreasing average of 1/2 through 1/n. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


noncomputable def harm (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i : ℝ)+1)
noncomputable def avg (n : ℕ) : ℝ := (harm n - 1) / ((n : ℝ) - 1)

@[simp] lemma harm_zero : harm 0 = 0 := by simp [harm]
@[simp] lemma harm_one : harm 1 = 1 := by simp [harm]
lemma harm_step (n : ℕ) : harm (n+1) = harm n + 1 / ((n : ℝ)+1) :=
  sum_range_succ _ n

lemma harm_interval {l u : ℕ} (h : l ≤ u) :
    ((u : ℝ)-l)/u ≤ harm u - harm l ∧ harm u - harm l ≤ ((u : ℝ)-l)/(l+1) := by
  induction u, h using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    rw [harm_step, Nat.cast_succ]
    have h₁ : (l : ℝ) ≤ u := by exact_mod_cast hu
    have h₂ : ((u : ℝ)-l)/(u+1) ≤ harm u - harm l := by
      by_cases he : u = 0
      · subst u
        have h : l = 0 := by omega
        simp [h]
      exact (div_le_div_of_nonneg_left (sub_nonneg.mpr h₁) (by positivity)
        (by linarith : (u : ℝ) ≤ u+1)).trans ih.1
    have h₃ := one_div_le_one_div_of_le (by positivity : (0:ℝ) < l+1)
      (add_le_add_right h₁ 1)
    constructor
    · rw [show (u:ℝ)+1-l = (u-l)+1 by ring, add_div]
      linarith only [h₂]
    rw [show (u:ℝ)+1-l = (u-l)+1 by ring, add_div]
    linarith only [h₃,ih.2]

lemma harm_logs {n : ℕ} (hn : 1 ≤ n) :
    Real.log (((n:ℝ)+1)/2) ≤ harm n - 1 ∧ harm n - 1 ≤ Real.log n ∧
    Real.log ((n:ℝ)+1) ≤ harm n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
    linarith only [Real.log_two_lt_d9]
  | succ n hn ih =>
    rw [harm_step, Nat.cast_succ]
    have hl (x : ℝ) (hx : 0 < x) : Real.log (x+1) - Real.log x ≤ 1/x := by
      rw [← Real.log_div (by positivity) hx.ne']
      apply (Real.log_le_sub_one_of_pos (by positivity)).trans
      field_simp
      linarith
    have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/(n+1))
    rw [Real.log_div (by positivity) (by positivity)] at hu
    have he : (n:ℝ)/(n+1)-1 = -(1/(n+1)) := by field_simp; ring
    rw [he] at hu
    rw [Real.log_div (by positivity) (by norm_num)]
    rw [Real.log_div (by positivity) (by norm_num)] at ih
    have hs := hl ((n:ℝ)+1) (by positivity)
    exact ⟨by linarith only [hs,ih.1], by linarith only [hu,ih.2.1],
      by linarith only [hs,ih.2.2]⟩

lemma two_cast {n : ℕ} (h : 2 ≤ n) : (1:ℝ) < n :=
  by exact_mod_cast (show 1 < n by omega)

lemma avg_bounds {n : ℕ} (h : 2 ≤ n) : 1/(n:ℝ) ≤ avg n ∧ avg n ≤ 1/2 := by
  have ht := harm_interval (l := 1) (show 1 ≤ n by omega)
  rw [harm_one,Nat.cast_one] at ht
  have h₁ := sub_pos.mpr (two_cast h)
  rw [avg, le_div_iff₀ h₁, div_le_iff₀ h₁]
  constructor
  · rw [div_mul_eq_mul_div,one_mul]
    exact ht.1
  rw [div_mul_eq_mul_div,one_mul,show (2:ℝ) = 1+1 by norm_num]
  exact ht.2

lemma avg_anti {l u : ℕ} (hl : 2 ≤ l) (h : l ≤ u) : avg u ≤ avg l := by
  have hc : (l:ℝ) ≤ u := by exact_mod_cast h
  have h₁ := sub_pos.mpr (two_cast hl)
  have h₂ := sub_pos.mpr ((two_cast hl).trans_le hc)
  have ht := (harm_interval h).2
  have hf := (one_div_le_one_div_of_le (show (0:ℝ) < l by positivity)
    (show (l:ℝ) ≤ l+1 by linarith)).trans (avg_bounds hl).1
  have hk := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hc)
  rw [← mul_div_assoc,mul_one] at hk
  have he : avg l * ((l:ℝ)-1) = harm l - 1 := div_mul_cancel₀ _ h₁.ne'
  unfold avg at *
  rw [div_le_iff₀ h₂]
  linarith only [ht,hk,he]

end Steps.Slope
