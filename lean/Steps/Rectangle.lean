import Steps.Vertical
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Move a vertical integral across a strip with an integrable power bound. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

def transverse (f : ℂ → ℂ) (a b t : ℝ) :=
  ∫ x : ℝ in a..b, f (ray x t)

def segment (f : ℂ → ℂ) (a t : ℝ) :=
  ∫ y : ℝ in -t..t, f (ray a y)

lemma rectangle {a b : ℝ} (h : a ≤ b) {f : ℂ → ℂ}
    (hd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s) (t : ℝ) :
    transverse f a b (-t) - transverse f a b t +
      I * segment f b t - I * segment f a t = 0 := by
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (ray a (-t)) (ray b t)
  simp only [ray_re,ray_im,smul_eq_mul] at H
  apply H
  intro z hz
  have hu : z.re ∈ Set.uIcc a b := hz.1
  rw [Set.uIcc_of_le h] at hu
  exact (hd z hu.1 hu.2).differentiableWithinAt

lemma trans_bound {a b : ℝ} (h : a ≤ b) {f : ℂ → ℂ} {C r : ℝ}
    (hb : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * (height s.im)^(-r)) (t : ℝ) :
    ‖transverse f a b t‖ ≤ C * (height t)^(-r) * |b-a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le h] at hx
  simpa only [ray_im] using hb (ray x t) (by rw [ray_re]; exact hx.1.le)
    (by rw [ray_re]; exact hx.2)

lemma line_int {a b : ℝ} {f : ℂ → ℂ} {C r : ℝ} (hr : 1 < r)
    (hd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * (height s.im)^(-r))
    {σ : ℝ} (h₁ : a ≤ σ) (h₂ : σ ≤ b) : VerticalIntegrable f σ := by
  have hc : Continuous fun t => f (ray σ t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (hd (ray σ t) (by rwa [ray_re]) (by rwa [ray_re])).continuousAt.comp
      (ray_cont _).continuousAt
  change Integrable fun t => f (ray σ t)
  refine ((decay hr).const_mul C).mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  simpa only [ray_im] using hb (ray σ t) (by rwa [ray_re]) (by rwa [ray_re])

lemma segment_limit {a : ℝ} {f : ℂ → ℂ} (h : VerticalIntegrable f a) :
    Tendsto (segment f a) atTop (𝓝 (∫ t : ℝ, f (ray a t))) :=
  intervalIntegral_tendsto_integral h tendsto_neg_atTop_atBot tendsto_id

theorem vertical_shift_strip {a b : ℝ} (h : a ≤ b) {f : ℂ → ℂ} {C r : ℝ} (hr : 1 < r)
    (hd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * (height s.im)^(-r)) :
    vertical b f = vertical a f := by
  have hh : Tendsto height atTop atTop :=
    tendsto_atTop_mono (fun t => by change t ≤ 1 + |t|; linarith [le_abs_self t]) tendsto_id
  have hv := (((tendsto_rpow_neg_atTop (show 0 < r by linarith)).comp hh).const_mul C).mul_const
    |b-a|
  rw [mul_zero,zero_mul] at hv
  have hl : Tendsto (transverse f a b) atTop (𝓝 0) :=
    squeeze_zero_norm (trans_bound h hb) hv
  have hu : Tendsto (fun t => transverse f a b (-t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hv
    intro t
    simpa [height] using trans_bound h hb (-t)
  have h₁ := segment_limit (line_int hr hd hb le_rfl h)
  have h₂ := segment_limit (line_int hr hd hb h le_rfl)
  have hdif := ((hu.sub hl).add (h₂.const_mul I)).sub (h₁.const_mul I)
  have h0 := tendsto_nhds_unique hdif (tendsto_const_nhds (x:=(0:ℂ)) |>.congr
    (fun t => (rectangle h hd t).symm))
  rw [sub_zero,zero_add,sub_eq_zero] at h0
  exact congrArg (unitFactor * ·) (mul_left_cancel₀ I_ne_zero h0)

end

end Steps.Contour
