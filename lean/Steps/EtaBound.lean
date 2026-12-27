import Steps.Moment
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Positivity

/-! An explicit disk on which an alternating sum is nonzero. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def centerPoint : ℂ := ↑(5/4 : ℝ)
def disc := Metric.ball centerPoint (3/4)

lemma disc_geometry {s : ℂ} (hs : s ∈ disc) :
    1/2 < s.re ∧ ‖s‖ < (5/4)*s.re := by
  have h : ‖s - centerPoint‖ < 3/4 := by simpa [disc,Metric.mem_ball,dist_eq_norm] using hs
  have hreal : -(3/4) < (s-centerPoint).re := by
    have hh := (Complex.abs_re_le_norm (s-centerPoint)).trans_lt h
    exact (abs_lt.mp hh).1
  simp [centerPoint] at hreal
  have hl : 1/2 < s.re := by linarith
  have hs' := (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3/4)).mpr h
  rw [Complex.sq_norm,Complex.normSq_apply] at hs'
  simp only [centerPoint,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
    sub_zero] at hs'
  refine ⟨hl,?_⟩
  apply (sq_lt_sq₀ (norm_nonneg _) (by linarith : (0:ℝ) ≤ (5/4)*s.re)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith [sq_nonneg (5*s.re-4)]

lemma split_tsum {V : Type*} [NormedAddCommGroup V] [CompleteSpace V] {f : ℕ → V}
    (hf : Summable f) :
    (∑' n, f n) = (∑' n, f (2*n)) + ∑' n, f (2*n+1) := by
  have he : Summable (fun n => f (2*n)) := hf.comp_injective (i:=fun n => 2*n)
    (by intro x y h; dsimp at h; omega)
  have ho : Summable (fun n => f (2*n+1)) := hf.comp_injective (i:=fun n => 2*n+1)
    (by intro x y h; dsimp at h; omega)
  exact hf.hasSum.unique (he.hasSum.even_add_odd ho.hasSum)

lemma even_weight {σ : ℝ} (hs : 1/2 < σ) : Summable fun n : ℕ => wt σ (2*n) := by
  have h : Summable (wt σ) := Real.summable_nat_rpow.mpr (by linarith)
  exact h.comp_injective (i:=fun n => 2*n) (by intro x y h; dsimp at h; omega)

lemma even_weight_bound {σ : ℝ} (hs : 1/2 < σ) :
    2*((2:ℝ)^σ-1) * (∑' n : ℕ, wt σ (2*n)) ≤ 1 := by
  have h : Summable (wt σ) := Real.summable_nat_rpow.mpr (by linarith)
  have he := even_weight hs
  have ho : Summable (fun n : ℕ => wt σ (2*n+1)) :=
    h.comp_injective (i:=fun n => 2*n+1) (by intro x y h; dsimp at h; omega)
  have h0 : wt σ 0 = 0 := by
    simp [wt,Real.zero_rpow (show -σ-1 ≠ 0 by linarith)]
  have h1 : wt σ 1 = 1 := by simp [wt]
  have ho' : (∑' n : ℕ, wt σ (2*n+1)) ≤ 1 + ∑' n : ℕ, wt σ (2*n) := by
    have hu : Summable (fun n : ℕ => wt σ (2*(n+1)+1)) := (summable_nat_add_iff (f:=fun n : ℕ => wt σ (2*n+1)) 1).mpr ho
    have hv : Summable (fun n : ℕ => wt σ (2*(n+1))) := (summable_nat_add_iff (f:=fun n : ℕ => wt σ (2*n)) 1).mpr he
    rw [ho.tsum_eq_zero_add,he.tsum_eq_zero_add]
    simp only [mul_zero,zero_add,h1,h0]
    apply add_le_add le_rfl
    refine hu.tsum_le_tsum (fun i => ?_) hv
    unfold wt
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (Nat.cast_le.mpr (Nat.le_succ _)) (by linarith)
  have h2 : 2*(2:ℝ)^σ * (∑' n : ℕ, wt σ (2*n)) = ∑' n, wt σ n := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [wt,wt,Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
      (by positivity),← mul_assoc,show -σ-1 = -(σ+1) by ring,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    have hne : (2:ℝ)^σ ≠ 0 := by positivity
    field_simp
  rw [split_tsum h] at h2
  linarith

lemma even_small {s : ℂ} (hs : s ∈ disc) :
    ‖s‖ * (∑' n : ℕ, wt s.re (2*n)) < 1 := by
  obtain ⟨hl,hu⟩ := disc_geometry hs
  have hz : ‖s‖ < 2*((2:ℝ)^s.re-1) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [Real.add_one_le_exp (Real.log 2*s.re),Real.log_two_gt_d9]
  have ht : 0 < ∑' n : ℕ, wt s.re (2*n) :=
    (even_weight hl).tsum_pos (fun n => wt_nn _ _) 1 (by unfold wt; positivity)
  exact (mul_lt_mul_of_pos_right hz ht).trans_le (even_weight_bound hl)

end

end Steps.Inverse
