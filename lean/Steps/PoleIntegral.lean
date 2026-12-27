import Steps.Perron

/-! Exact integral of the removed simple pole, including the endpoint. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

lemma vertical_int_congr {σ : ℝ} {f g : ℂ → ℂ} (h : ∀ s : ℂ, s.re = σ → f s = g s)
    (hg : VerticalIntegrable g σ) : VerticalIntegrable f σ :=
  Integrable.congr hg (Eventually.of_forall fun t => (h _ (ray_re σ t)).symm)

lemma ray_shift (σ t : ℝ) : ray σ t - 1 = ray (σ-1) t := by
  unfold ray
  push_cast
  ring

lemma vertical_shift (σ : ℝ) (f : ℂ → ℂ) :
    vertical σ (fun s => f (s-1)) = vertical (σ-1) f := by
  simp only [vertical,ray_shift]

lemma shift_int {σ : ℝ} {f : ℂ → ℂ} (hf : VerticalIntegrable f (σ-1)) :
    VerticalIntegrable (fun s => f (s-1)) σ := by
  change Integrable fun t => f (ray σ t - 1)
  simp only [ray_shift]
  exact hf

lemma weight_integral {σ x : ℝ} (hσ : 1/2 ≤ σ) (hx : 1 ≤ x) :
    vertical σ (weight x) = (x:ℂ) - 1 := by
  have hp : 0 < x := by linarith
  have h : weight x = fun s => (x:ℂ)*((↑(1/x):ℂ)^(-s)*denom s) := by
    funext s
    rw [weight,ratio_power hp zero_lt_one,ofReal_one,Complex.one_cpow,div_one,mul_assoc]
  rw [h,vertical_mul,ramp_inverse hσ (by positivity),ramp_mul hp,max_eq_left (sub_nonneg.mpr hx)]
  push_cast
  rfl

lemma pole_calc {s : ℂ} (hs : s.re = 3) {x : ℝ} (hx : 0 < x) :
    weight x s / (s-1) = (2:ℂ)⁻¹ * (x * weight x (s-1) - weight x s) := by
  have h₀ : 0 < s.re := by linarith
  have h₁ := re_ne h₀
  have h₂ := re_add_ne h₀
  have h₃ : s-1 ≠ 0 := re_ne (by simp; linarith)
  have h₄ := ofReal_ne_zero.mpr hx.ne'
  unfold weight denom
  rw [sub_add_cancel,cpow_sub _ _ h₄,cpow_one]
  field_simp
  ring

lemma pole_formula {x : ℝ} (hx : 1 ≤ x) :
    VerticalIntegrable (fun s => weight x s / (s-1)) 3 ∧
      vertical 3 (fun s => weight x s / (s-1)) = ((x:ℂ)-1)^2/2 := by
  have h₁ : 1/2 ≤ (3:ℝ)-1 := by norm_num
  have h₂ : 1/2 ≤ (3:ℝ) := by norm_num
  have hp : 0 < x := by linarith
  have hf : VerticalIntegrable (fun s => (x:ℂ)*weight x (s-1)) 3 :=
    Integrable.const_mul (shift_int (σ:=3) (weight_int hp h₁)) _
  have hg := weight_int hp h₂
  have h : ∀ s : ℂ, s.re = 3 → weight x s / (s-1) =
      (2:ℂ)⁻¹ * (x * weight x (s-1) - weight x s) := fun _ hs => pole_calc hs hp
  constructor
  · exact vertical_int_congr h (Integrable.const_mul (Integrable.sub hf hg) _)
  · rw [vertical_congr h,vertical_mul,vertical_sub hf hg,vertical_mul,
      vertical_shift,weight_integral h₁ hx,weight_integral h₂ hx]
    ring

end

end Steps.Contour
