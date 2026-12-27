import Steps.Rectangle
import Steps.RightLine

/-! A smoothed formula on any fixed line strictly to the right of one half. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse

def Slow (τ : Line) (F : ℂ → ℂ) :=
  ∀ σ : ℝ, τ.val < σ → σ ≤ 1 → ∀ δ : ℝ, 0 < δ →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, σ ≤ s.re → s.re ≤ 3 → ‖F s‖ ≤ B * (height s.im)^δ

def Continuation (τ : Line) (F : ℂ → ℂ) (a : ℕ → ℂ) (μ : ℂ) :=
  (∀ s : ℂ, s.re = 3 → LSeriesSummable a s) ∧
  (∀ s : ℂ, s.re = 3 → F s = LSeries a s - μ/(s-1)) ∧
  (∀ s : ℂ, τ.val < s.re → DifferentiableAt ℂ F s) ∧ Slow τ F

lemma strip_decay {x δ B : ℝ} (hx : 1 ≤ x) {s : ℂ}
    (hl : 1/2 < s.re) (hu : s.re ≤ 3) {z : ℂ} (hz : ‖z‖ ≤ B * (height s.im)^δ) :
    ‖weight x s * z‖ ≤ (x * x^(3:ℝ) * 9 * B) * (height s.im)^(-(2-δ)) := by
  have hp : 0 < x := by linarith
  have hh := ht_pos s.im
  rw [norm_mul,weight_norm hp]
  have hd := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hu) hp.le)
      (denom_bound hl.le) (norm_nonneg _) (by positivity))
    hz (norm_nonneg _) (by positivity)
  refine hd.trans (le_of_eq ?_)
  rw [show -(2-δ) = -2+δ by ring,Real.rpow_add hh]
  ring

def Window (σ : ℝ) (F : ℂ → ℂ) (a : ℕ → ℂ) (μ : ℂ) :=
  (∀ s : ℂ, s.re = 3 → LSeriesSummable a s) ∧
  (∀ s : ℂ, s.re = 3 → F s = LSeries a s - μ/(s-1)) ∧
  (∀ s : ℂ, σ ≤ s.re → DifferentiableAt ℂ F s) ∧
  ∀ δ : ℝ, 0 < δ →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, σ ≤ s.re → s.re ≤ 3 → ‖F s‖ ≤ B * (height s.im)^δ

lemma shifted_window {σ : ℝ} {F : ℂ → ℂ} {a : ℕ → ℂ} {μ : ℂ} (h : Window σ F a μ)
    (hl : 1/2 < σ) (h3 : σ ≤ 3) {N : ℕ} (hN : 0 < N) :
    VerticalIntegrable (fun s => weight N s * F s) σ ∧
    vertical σ (fun s => weight N s * F s) = regularSum a μ N := by
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  obtain ⟨B,_,hf⟩ := h.2.2.2 (1/2) (by norm_num)
  have hd : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 3 →
      DifferentiableAt ℂ (fun s => weight N s * F s) s :=
    fun s hs _ => (weight_diff (by linarith) (by linarith)).mul (h.2.2.1 s hs)
  have hm := fun (s : ℂ) (h₁ : σ ≤ s.re) (h₂ : s.re ≤ 3) =>
    strip_decay hp (hl.trans_le h₁) h₂ (hf s h₁ h₂)
  have hr : (1 : ℝ) < 2 - 1/2 := by norm_num
  exact ⟨line_int hr hd hm le_rfl h3,(vertical_shift_strip h3 hr hd hm).symm.trans
    (right_line h.1 h.2.1 hN (line_int hr hd hm h3 le_rfl))⟩

lemma shifted {τ : Line} {F : ℂ → ℂ} {a : ℕ → ℂ} {μ : ℂ} (h : Continuation τ F a μ)
    {σ : ℝ} (hl : τ.val < σ) (hu : σ ≤ 1) {N : ℕ} (hN : 0 < N) :
    VerticalIntegrable (fun s => weight N s * F s) σ ∧
    vertical σ (fun s => weight N s * F s) = regularSum a μ N :=
  shifted_window ⟨h.1,h.2.1,fun s hs => h.2.2.1 s (hl.trans_le hs),h.2.2.2 σ hl hu⟩
    (τ.property.1.trans_lt hl) (by linarith) hN

end

end Steps.Contour
