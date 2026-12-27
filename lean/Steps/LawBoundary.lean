import Steps.LawSwap
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! Continuous boundary values imply decay of every fixed smoothing. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open FourierTransform

lemma spectral_vanish (A : ℝ → ℂ) {c : ℝ} (hc : 0 < c) :
    Tendsto (spectral A c) atTop (𝓝 0) := by
  let U := Set.Ioc (0:ℝ) 1
  let f : ℝ → ℂ := U.indicator (fun t : ℝ => (1-(t:ℂ))*A (c*t))
  have hp := Real.pi_pos
  have ht : Tendsto (fun x : ℝ => -(c/(2*Real.pi)*x)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (show 0 < c/(2*Real.pi) by positivity))).mono_right
        atBot_le_cocompact
  refine ((Real.zero_at_infty_fourierIntegral f).comp ht).congr'
    (Eventually.of_forall fun x => ?_)
  rw [Function.comp_apply,Real.fourierIntegral_eq',spectral,← integral_indicator
    measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hi (y w : ℝ) : inner ℝ y w = w*y := rfl
  by_cases h : t ∈ Set.Ioc (0:ℝ) 1
  · simp only [f,U,Set.indicator_of_mem h,smul_eq_mul,wave,hi]
    rw [show -2 * Real.pi * (-(c/(2*Real.pi)*x)*t) = t*(c*x) by field_simp]
    ring
  · simp only [f,U,Set.indicator_of_notMem h,smul_zero]

def Boundary (D : ℝ → ℝ) :=
  ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
    ∀ a : ℝ, 0 < a → signal (damp D a) = F a

lemma spectral_cont {F : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry F)) (c x : ℝ) :
    Continuous (fun a => spectral (F a) c x) := by
  let g := fun a t : ℝ => (1-(t:ℂ))*wave (t*(c*x))*F a (c*t)
  have hg : Continuous (Function.uncurry g) := by
    have hs : Continuous (fun p : ℝ × ℝ => F p.1 (c*p.2)) :=
      hf.comp (show Continuous (fun p : ℝ × ℝ => (p.1,c*p.2)) by fun_prop)
    dsimp [Function.uncurry,g]
    exact Continuous.mul (by fun_prop) hs
  simpa only [spectral,intervalIntegral.integral_of_le zero_le_one,g] using
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1

theorem tends {D : ℝ → ℝ} {B : ℝ} (hm : Measurable D)
    (hD : ∀ u ≤ 0, D u = 0) (hb : ∀ x, |D x| ≤ B) (hf : Boundary D) : Vanish D := by
  obtain ⟨F,hF,he⟩ := hf
  intro c hc
  have hbdy (x : ℝ) : blur D c x = c * (spectral (F 0) c x).re := by
    rw [blur_change hD hc]
    congr 1
    apply tendsto_nhds_unique (blur_boundary hm hb hc x)
    have h := (continuous_re.comp (spectral_cont hF c x)).continuousAt
      (x:=0) |>.continuousWithinAt (s:=Set.Ioi 0)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [swap_packet (damp_meas hm a) (damp_int hm hb ha),he a ha]
    rfl
  have h := (continuous_re.continuousAt.tendsto.comp (spectral_vanish (F 0) hc)).const_mul c
  simpa only [funext hbdy,Function.comp_def,zero_re,mul_zero] using h

end

end Steps.PrimeLaw
