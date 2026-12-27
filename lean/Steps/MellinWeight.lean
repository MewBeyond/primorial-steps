import Steps.Vertical
import Mathlib.NumberTheory.LSeries.Basic

/-! The integrated Perron kernel for one Dirichlet coefficient. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

lemma vertical_mul (σ : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    vertical σ (fun s => c * f s) = c * vertical σ f := by
  unfold vertical
  rw [integral_const_mul,mul_left_comm]

lemma vertical_sub {σ : ℝ} {f g : ℂ → ℂ} (hf : VerticalIntegrable f σ)
    (hg : VerticalIntegrable g σ) :
    vertical σ (fun s => f s - g s) = vertical σ f - vertical σ g := by
  simp only [vertical,ray,integral_sub hf hg,mul_sub]

lemma vertical_congr {σ : ℝ} {f g : ℂ → ℂ} (h : ∀ s : ℂ, s.re = σ → f s = g s) :
    vertical σ f = vertical σ g := by
  unfold vertical
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun t => h _ (ray_re σ t))

def weight (x : ℝ) (s : ℂ) := (x:ℂ) * (x:ℂ)^s * denom s

lemma weight_diff {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (weight x) s :=
  ((differentiableAt_const _).mul (differentiableAt_id.const_cpow
    (Or.inl (ofReal_ne_zero.mpr hx.ne')))).mul (denom_diff hs)

lemma weight_norm {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖weight x s‖ = x * x^s.re * ‖denom s‖ := by
  rw [weight,norm_mul,norm_mul,Complex.norm_of_nonneg hx.le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]

lemma ratio_power {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    (↑(y/x):ℂ)^(-s) = (x:ℂ)^s / (y:ℂ)^s := by
  have hr := Complex.mul_cpow_ofReal_nonneg (div_pos hy hx).le hx.le s
  rw [← ofReal_mul,div_mul_cancel₀ y hx.ne'] at hr
  have hm : (↑(y/x):ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (div_pos hy hx).ne'))
  have hz : (x:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  rw [cpow_neg,hr]
  field_simp

lemma ramp_mul {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (x:ℂ) * ramp (y/x) = ↑(max (x-y) 0) := by
  rw [ramp,← ofReal_mul,mul_max_of_nonneg _ _ hx.le,mul_sub,mul_one,
    mul_div_cancel₀ _ hx.ne',mul_zero]

lemma coefficient_integral {x σ : ℝ} (hx : 0 < x) (hσ : 1/2 ≤ σ) (a : ℕ → ℂ) (n : ℕ) :
    vertical σ (fun s => weight x s * LSeries.term a s n) =
      if n = 0 then 0 else (↑(max (x-n) 0):ℂ) * a n := by
  by_cases hn : n = 0
  · simp [hn,vertical]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [if_neg hn,← ramp_mul hx,← ramp_inverse hσ (div_pos hp hx),mul_comm _ (a n),
    ← vertical_mul,← vertical_mul]
  refine vertical_congr fun s _ => ?_
  rw [weight,LSeries.term_of_ne_zero hn,ratio_power hx hp,ofReal_natCast]
  ring

end

end Steps.Contour
