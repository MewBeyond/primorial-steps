import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A normalized logarithm on a disk, constructed from a primitive. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Metric

lemma normalized_log {c : ℂ} {R : ℝ} (hr : 0 < R) {f : ℂ → ℂ}
    (hd : ∀ z ∈ ball c R, DifferentiableAt ℂ f z)
    (hn : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g c = 0 ∧ ∀ z ∈ ball c R,
      HasDerivAt g (deriv f z / f z) z ∧ f z = f c * Complex.exp (g z) := by
  have hf : DifferentiableOn ℂ f (ball c R) := fun z hz =>
    (hd z hz).differentiableWithinAt
  have hder := (hf.analyticOnNhd isOpen_ball).deriv.differentiableOn
  obtain ⟨G,hG⟩ := (hder.div hf hn).isExactOn_ball
  let g := fun z => G z - G c
  have h0 : g c = 0 := sub_self _
  have hg : ∀ z ∈ ball c R, HasDerivAt g (deriv f z / f z) z :=
    fun z hz => (hG z hz).sub_const _
  let h := fun z => f z * Complex.exp (-g z)
  have hh : ∀ z ∈ ball c R, HasDerivAt h 0 z := by
    intro z hz
    have ha := (hd z hz).hasDerivAt.mul (hg z hz).neg.cexp
    have he : deriv f z * Complex.exp (-g z) +
        f z * (Complex.exp (-g z) * -(deriv f z / f z)) = 0 := by
      have := hn z hz
      field_simp
      ring
    simp only [Pi.neg_apply,he] at ha
    exact ha
  refine ⟨g,h0,?_⟩
  intro z hz
  have hc : h z = h c := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball c R).isPreconnected (fun u hu => (hh u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hh u hu).deriv) hz (mem_ball_self hr)
  simp only [h,h0,Complex.exp_zero,div_one,Complex.exp_neg,← div_eq_mul_inv] at hc
  exact ⟨hg z hz,(div_eq_iff (Complex.exp_ne_zero _)).mp hc⟩

lemma halfplane {M : ℝ} (hm : 0 < M) {w : ℂ} (hw : w.re < M) :
    ‖w‖ < ‖(↑(2*M):ℂ)-w‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
    sub_re,ofReal_re,sub_im,ofReal_im]
  nlinarith

end

end Steps.Contour
