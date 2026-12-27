import Steps.DiscLog

/-! A logarithmic derivative estimate via the disk form of Schwarz's lemma. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Metric

lemma real_part_control {R M : ℝ} (hr : 0 < R) (hm : 0 < M)
    {g : ℂ → ℂ} {c : ℂ} (h0 : g c = 0) (hd : DifferentiableOn ℂ g (ball c R))
    (hb : ∀ z ∈ ball c R, (g z).re < M)
    {z : ℂ} {d : ℝ} (hp : 0 < d) (hz : dist z c + d < R) :
    ‖g z‖ < 2 * M * R / d := by
  let G := fun z => g z / (↑(2*M) - g z)
  have he : G c = 0 := by simp [G,h0]
  have hu : ∀ z ∈ ball c R, 0 < ‖(↑(2*M):ℂ)-g z‖ :=
    fun z h => (norm_nonneg _).trans_lt (halfplane hm (hb z h))
  have hg : DifferentiableOn ℂ G (ball c R) :=
    hd.div ((differentiableOn_const _).sub hd) (fun z h => norm_pos_iff.mp (hu z h))
  have hmap : Set.MapsTo G (ball c R) (ball (G c) 1) := by
    intro y hy
    rw [mem_ball,he,dist_zero_right]
    simp only [G,norm_div,div_lt_one (hu y hy)]
    exact halfplane hm (hb y hy)
  have hzc : z ∈ ball c R := mem_ball.mpr (by linarith)
  have h := dist_le_div_mul_dist_of_mapsTo_ball hg hmap hzc
  rw [he,dist_zero_right] at h
  simp only [G,norm_div,one_div,inv_mul_eq_div] at h
  have h₁ := (div_le_div_iff₀ (hu z hzc) hr).mp h
  have h₂ := norm_sub_le (↑(2*M):ℂ) (g z)
  rw [Complex.norm_of_nonneg (by positivity)] at h₂
  apply (lt_div_iff₀ hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ dist z c from dist_nonneg),norm_nonneg (g z)]

theorem log_derivative_bound {R M d : ℝ} (hr : 0 < R) (hm : 0 < M) (hp : 0 < d)
    {f : ℂ → ℂ} {c : ℂ} (hd : ∀ z ∈ ball c R, DifferentiableAt ℂ f z)
    (hn : ∀ z ∈ ball c R, f z ≠ 0)
    (hb : ∀ z ∈ ball c R, ‖f z‖ < ‖f c‖ * Real.exp M)
    {z : ℂ} (hz : dist z c + 2*d ≤ R) :
    ‖deriv f z / f z‖ ≤ (4*R/d^2) * M := by
  obtain ⟨g,h0,hg⟩ := normalized_log hr hd hn
  have ha : DifferentiableOn ℂ g (ball c R) :=
    fun y hy => (hg y hy).1.differentiableAt.differentiableWithinAt
  have hu : ∀ y ∈ ball c R, (g y).re < M := by
    intro y hy
    have hh := hb y hy
    rw [(hg y hy).2,norm_mul,norm_exp] at hh
    exact Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hh (norm_nonneg _))
  have hs : ∀ y ∈ ball z d, dist y c + d < R := fun y hy =>
    by linarith [mem_ball.mp hy,dist_triangle y z c]
  have hsmall : ∀ y ∈ ball z d, ‖g y‖ < 2*M*R/d := fun y hy =>
    real_part_control hr hm h0 ha hu hp (hs y hy)
  have ht : ball z d ⊆ ball c R := fun y hy =>
    mem_ball.mpr (by linarith [hs y hy])
  have hm' : Set.MapsTo g (ball z d) (ball (g z) (2*M*R/d + 2*M*R/d)) := by
    intro y hy
    rw [mem_ball,dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (add_lt_add (hsmall y hy) (hsmall z (mem_ball_self hp)))
  rw [← (hg z (ht (mem_ball_self hp))).1.deriv]
  refine (norm_deriv_le_div_of_mapsTo_ball (ha.mono ht) hm' hp).trans (le_of_eq ?_)
  ring

end

end Steps.Contour
