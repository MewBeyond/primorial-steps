import Steps.LogEstimate
import Steps.ContourBand

/-! Subpower growth of a logarithmic derivative from elementary polynomial growth
    in a zero-free half-plane. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Metric

def PolynomialSize (f : ℂ → ℂ) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, 1/2 < z.re → z.re ≤ 6 → ‖f z‖ ≤ C * (height z.im)^2

def BaseSize (f : ℂ → ℂ) :=
  ∀ z : ℂ, z.re = 3 → 1/2 ≤ ‖f z‖

lemma neighbourhood {s z : ℂ} (hz : z ∈ ball (ray 3 s.im) (5/2)) :
    1/2 < z.re ∧ z.re ≤ 6 ∧ height z.im ≤ 4 * height s.im := by
  rw [mem_ball,dist_eq_norm] at hz
  have hx := (abs_re_le_norm _).trans_lt hz
  have hy := (abs_im_le_norm _).trans_lt hz
  rw [sub_re,ray_re,abs_lt] at hx
  rw [sub_im,ray_im] at hy
  refine ⟨by linarith,by linarith,?_⟩
  unfold height
  linarith [abs_sub_abs_le_abs_sub z.im s.im,abs_nonneg s.im]

lemma log_budget {C u δ : ℝ} (hc : 1 ≤ C) (hu : 1 ≤ u) (hp : 0 < δ) :
    Real.log (64*C*u^2) ≤ (Real.log (64*C) + 2/δ) * u^δ := by
  have h1 : 0 < C := by linarith
  have h2 : 0 < u := by linarith
  have h3 := mul_le_mul_of_nonneg_left (Real.one_le_rpow hu hp.le)
    (Real.log_nonneg (show 1 ≤ 64*C by linarith))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  rw [add_mul,div_mul_eq_mul_div]
  nlinarith [Real.log_le_rpow_div h2.le hp,show 2*u^δ/δ = 2*(u^δ/δ) by ring]

lemma ratio_growth {f : ℂ → ℂ} {C : ℝ} (hc : 1 ≤ C)
    (hh : ∀ z : ℂ, 1/2 < z.re → z.re ≤ 6 → ‖f z‖ ≤ C * (height z.im)^2)
    (hb : BaseSize f) (s : ℂ) :
    0 < Real.log (64*C*(height s.im)^2) ∧
      ∀ z ∈ ball (ray 3 s.im) (5/2),
        ‖f z‖ < ‖f (ray 3 s.im)‖ * Real.exp (Real.log (64*C*(height s.im)^2)) := by
  have hp : 0 < C := by linarith
  have hu := ht_pos s.im
  refine ⟨Real.log_pos ?_,?_⟩
  · have h := ht_ge s.im
    nlinarith [mul_le_mul hc (show 1 ≤ (height s.im)^2 by nlinarith) zero_le_one hp.le]
  intro z hz
  rw [Real.exp_log (by positivity)]
  obtain ⟨hl,h₀,h₁⟩ := neighbourhood hz
  have h₂ := mul_le_mul_of_nonneg_right (hb _ (ray_re 3 s.im))
    (by positivity : 0 ≤ 64*C*(height s.im)^2)
  refine (hh z hl h₀).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_pos _).le h₁ 2) hp.le).trans_lt ?_
  nlinarith [show 0 < C * (height s.im)^2 by positivity]

theorem slow_above {β : ℝ} (hlow : 1/2 ≤ β) (hhigh : β ≤ 1) {f : ℂ → ℂ}
    (hd : ∀ z : ℂ, β < z.re → DifferentiableAt ℂ f z)
    (hn : ∀ z : ℂ, β < z.re → f z ≠ 0)
    (hf : PolynomialSize f) (hb : BaseSize f) :
    ∀ σ : ℝ, β < σ → ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ,
      σ ≤ s.re → s.re ≤ 3 → ‖-deriv f s / f s‖ ≤ B * (height s.im)^δ := by
  obtain ⟨C,hc,hh⟩ := hf
  intro σ hσ δ hp
  let d := (σ-β)/2
  have hR : 0 < 3-β := by linarith [hhigh]
  have h : 0 < d := by unfold d; linarith
  have hk : 0 ≤ Real.log (64*C) := Real.log_nonneg (by linarith)
  refine ⟨(4*(3-β)/d^2)*(Real.log (64*C) + 2/δ),by positivity,?_⟩
  intro s hl hu
  obtain ⟨hm,hg⟩ := ratio_growth hc hh hb s
  have hsmall : ball (ray 3 s.im) (3-β) ⊆ ball (ray 3 s.im) (5/2) :=
    ball_subset_ball (by linarith [hlow])
  have hleft (z : ℂ) (hz : z ∈ ball (ray 3 s.im) (3-β)) : β < z.re := by
    rw [mem_ball,dist_eq_norm] at hz
    have hx := (abs_re_le_norm _).trans_lt hz
    rw [sub_re,ray_re,abs_lt] at hx
    linarith
  have hr : dist s (ray 3 s.im) + 2*d ≤ 3-β := by
    rw [dist_eq_norm,← as_ray s,ray_im,ray,ray,add_sub_add_right_eq_sub,← ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonpos (by linarith : s.re-3 ≤ 0)]
    unfold d
    linarith
  rw [neg_div,norm_neg,mul_assoc]
  exact (log_derivative_bound hR hm h
    (fun z hz => hd z (hleft z hz)) (fun z hz => hn z (hleft z hz))
      (fun z hz => hg z (hsmall hz)) hr).trans (mul_le_mul_of_nonneg_left (log_budget hc (ht_ge _) hp) (by positivity))

theorem slow_log {τ : Steps.Inverse.Line} {f : ℂ → ℂ}
    (hd : ∀ z : ℂ, τ.val < z.re → DifferentiableAt ℂ f z)
    (hn : ∀ z : ℂ, τ.val < z.re → f z ≠ 0)
    (hf : PolynomialSize f) (hb : BaseSize f) :
    Slow τ (fun s => -deriv f s / f s) :=
  fun σ hσ _ => slow_above τ.property.1 τ.property.2.le hd hn hf hb σ hσ

end

end Steps.Contour
