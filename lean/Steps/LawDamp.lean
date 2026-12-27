import Steps.LawBlur
import Mathlib.MeasureTheory.Integral.Prod

/-! The smoothed boundary is recovered by letting the damping tend to zero. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Contour

def damp (D : ℝ → ℝ) (a u : ℝ) := D u * Real.exp (-a*u)

def blurAt (D : ℝ → ℝ) (c x : ℝ) := ∫ u in Set.Ioi (0:ℝ), D u * bump (c*(x-u))

lemma blur_change {D : ℝ → ℝ} (hD : ∀ u ≤ 0, D u = 0) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    blur D c x = c * blurAt D c x := by
  let f := fun u => D u * bump (c*(x-u))
  have he : ∀ u ∈ (Set.Ioi (0:ℝ))ᶜ, f u = 0 := by
    intro u hu
    dsimp [f]
    rw [hD u (le_of_not_gt hu),zero_mul]
  change blur D c x = c * ∫ u in Set.Ioi (0:ℝ), f u
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he,
    ← integral_sub_left_eq_self f volume x,← abs_of_pos hc,← smul_eq_mul,
    ← Measure.integral_comp_div (fun u => f (x-u))]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp [f]
  rw [sub_sub_cancel,mul_div_cancel₀ _ hc.ne',abs_of_pos hc]

variable {D : ℝ → ℝ} {B a c : ℝ}

lemma damp_meas (hm : Measurable D) (a : ℝ) : Measurable (damp D a) :=
  hm.mul ((measurable_const.mul measurable_id).exp)

lemma damp_int (hm : Measurable D) (hb : ∀ x, |D x| ≤ B) (ha : 0 < a) :
    IntegrableOn (damp D a) (Set.Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul B).mono'
    (damp_meas hm a).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [damp,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (hb _) (Real.exp_pos _).le

lemma blur_boundary (hm : Measurable D) (hb : ∀ x, |D x| ≤ B)
    (hc : 0 < c) (x : ℝ) :
    Tendsto (fun a => blurAt (damp D a) c x) (𝓝[>] 0) (𝓝 (blurAt D c x)) := by
  have hi : Integrable (fun u : ℝ => bump (c*(x-u))) :=
    ((integrable_comp_mul_left_iff bump hc.ne').mpr bump_int).comp_sub_left x
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun a u => damp D a u*bump (c*(x-u))) (f:=fun u => D u*bump (c*(x-u)))
    (fun u => B*bump (c*(x-u)))
    (Eventually.of_forall fun a => ((damp_meas hm a).mul
      (Continuous.measurable (by fun_prop))).aestronglyMeasurable) ?_
    (hi.const_mul B).integrableOn ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [damp,norm_mul,Real.norm_of_nonneg (bump_nn _),norm_mul,Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_right _ (bump_nn _)
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt ha)) (le_of_lt hu)))).trans (hb _)
  refine Eventually.of_forall fun u => ?_
  have h : Continuous (fun a => damp D a u*bump (c*(x-u))) := by unfold damp; fun_prop
  simpa [ContinuousWithinAt,damp] using h.continuousAt (x:=0) |>.continuousWithinAt (s:=Set.Ioi 0)

end

end Steps.PrimeLaw
