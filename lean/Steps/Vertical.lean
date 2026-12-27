import Steps.Ramp

/-! Vertical integrals and a uniform integrable bound. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

def ray (σ t : ℝ) : ℂ := σ + t*I

@[simp] lemma ray_re (σ t : ℝ) : (ray σ t).re = σ := by simp [ray]
@[simp] lemma ray_im (σ t : ℝ) : (ray σ t).im = t := by simp [ray]

lemma ray_cont (σ : ℝ) : Continuous (ray σ) := by unfold ray; fun_prop

lemma as_ray (z : ℂ) : ray z.re z.im = z := by simp [ray]

def height (t : ℝ) := 1 + |t|

lemma ht_ge (t : ℝ) : 1 ≤ height t := by unfold height; simp

lemma ht_pos (t : ℝ) : 0 < height t := zero_lt_one.trans_le (ht_ge t)

lemma ht_le {s : ℂ} (hs : 1/2 ≤ s.re) : height s.im ≤ 3 * ‖s‖ := by
  unfold height
  linarith [abs_im_le_norm s,re_le_norm s]

lemma denom_bound {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖denom s‖ ≤ 9 * (height s.im)^(-(2:ℝ)) := by
  have hp : 0 < s.re := by linarith
  have h' := ht_le (show 1/2 ≤ (s+1).re by simp; linarith)
  simp only [add_im,one_im,add_zero] at h'
  have ha := mul_le_mul (ht_le hs) h' (ht_pos _).le (by positivity)
  have h1 := norm_pos_iff.mpr (re_ne hp)
  have h2 := norm_pos_iff.mpr (re_add_ne hp)
  have h3 := ht_pos s.im
  rw [denom,norm_div,norm_one,norm_mul,Real.rpow_neg h3.le,Real.rpow_two]
  field_simp
  nlinarith

lemma denom_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ denom s :=
  (differentiableAt_const _).div (differentiableAt_id.mul (differentiableAt_id.add_const 1))
    (mul_ne_zero (re_ne hs) (re_add_ne hs))

lemma decay {a : ℝ} (ha : 1 < a) : Integrable (fun t => (height t)^(-a)) :=
  integrable_one_add_norm (E:=ℝ) (r:=a) (by simpa using ha)

lemma denom_int {σ : ℝ} (hσ : 1/2 ≤ σ) : VerticalIntegrable denom σ := by
  have hc : Continuous fun t => denom (ray σ t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (denom_diff (s:=ray σ t) (by rw [ray_re]; linarith)).continuousAt.comp
      (ray_cont σ).continuousAt
  refine ((decay (by norm_num : (1:ℝ)<2)).const_mul 9).mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    simpa only [ray_im] using denom_bound (s:=ray σ t) (by rwa [ray_re])

def unitFactor : ℂ := ↑(1/(2*Real.pi) : ℝ)

def vertical (σ : ℝ) (f : ℂ → ℂ) := unitFactor * ∫ t : ℝ, f (ray σ t)

lemma ramp_inverse {σ : ℝ} (hσ : 1/2 ≤ σ) {x : ℝ} (hx : 0 < x) :
    vertical σ (fun s => (x:ℂ)^(-s)*denom s) = ramp x := by
  have hm : ∀ t : ℝ, mellin ramp (ray σ t) = denom (ray σ t) :=
    fun t => (ramp_mellin (s:=ray σ t) (by rw [ray_re]; linarith)).2
  have hv : VerticalIntegrable (mellin ramp) σ := by
    change Integrable (fun t => mellin ramp (ray σ t))
    simp_rw [hm]
    exact denom_int hσ
  have hu := mellin_inversion σ ramp hx (ramp_mellin
    (s:=↑σ) (by rw [ofReal_re]; linarith)).1 hv (ramp_cont.continuousAt)
  rw [mellinInv,real_smul] at hu
  simp only [smul_eq_mul] at hu
  unfold vertical unitFactor
  simp_rw [← hm]
  exact hu

end

end Steps.Contour
