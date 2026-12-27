import Steps.DifferenceKernel

/-! Interpolate the two estimates, then integrate an absolutely convergent majorant. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

lemma interpolated {x ε : ℝ} (hx : 1 ≤ x) (hp : 0 < ε) (hu : ε ≤ 1)
    {s : ℂ} (hl : 1/2 < s.re) (hs : s.re ≤ 1) :
    ‖weight (x+1) s - weight x s‖ ≤
      45*x^(s.re+ε) * (height s.im)^(-(1+ε)) := by
  have hx0 : 0 < x := by linarith
  have hh := ht_pos s.im
  have he : 45*x^(s.re+ε) * (height s.im)^(-(1+ε)) =
      45*x^s.re / height s.im * (x / height s.im)^ε := by
    rw [Real.rpow_add hx0,Real.rpow_neg hh.le,Real.rpow_add hh,Real.rpow_one,
      Real.div_rpow hx0.le hh.le]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  by_cases h : 1 ≤ x / height s.im
  · refine (difference_low hx hl hs).trans ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      hh.le).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h hp.le))
  have hq : x / height s.im ≤ (x / height s.im)^ε := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hx0 hh) (not_le.mp h).le hu
  refine (difference_high hx hl hs).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 45*x^s.re/height s.im))
  exact le_of_eq (by ring)

lemma left_integrand {F : ℂ → ℂ} {σ ε B : ℝ} (hl : 1/2 < σ) (hu : σ ≤ 1)
    (hp : 0 < ε) (he : ε ≤ 1)
    (hb : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 3 → ‖F s‖ ≤ B * (height s.im)^(ε/2))
    {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    ‖weight (x+1) (ray σ t) * F (ray σ t) - weight x (ray σ t) * F (ray σ t)‖ ≤
    (45*B*x^(σ+ε)) * (height t)^(-(1+ε/2)) := by
  have hh := ht_pos t
  have hv : ‖F (ray σ t)‖ ≤ B*(height t)^(ε/2) := by
    simpa only [ray_im] using hb (ray σ t) (by simp) (by rw [ray_re]; linarith)
  have hw := interpolated hx hp he (s:=ray σ t) (by rwa [ray_re]) (by rwa [ray_re])
  rw [ray_re,ray_im] at hw
  rw [← sub_mul,norm_mul]
  refine (mul_le_mul hw hv (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [show -(1+ε/2) = -(1+ε)+ε/2 by ring,Real.rpow_add hh]
  ring

def expense (ε B : ℝ) :=
  ‖unitFactor‖ * (45 * B * ∫ t : ℝ, (height t)^(-(1+ε/2)))

variable {τ : Steps.Inverse.Line}

lemma regular_estimate {F : ℂ → ℂ} {a : ℕ → ℂ} {μ : ℂ} (h : Continuation τ F a μ)
    {σ ε B : ℝ} (hl : τ.val < σ) (hu : σ ≤ 1) (hp : 0 < ε) (he : ε ≤ 1)
    (hb : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 3 → ‖F s‖ ≤ B * (height s.im)^(ε/2))
    {N : ℕ} (hn : 0 < N) :
    ‖Steps.Inverse.pref a N - μ * N + μ/2‖ ≤ expense ε B * (N:ℝ)^(σ+ε) := by
  obtain ⟨h0,e0⟩ := shifted h hl hu hn
  obtain ⟨h1,e1⟩ := shifted h hl hu (Nat.succ_pos N)
  rw [← finite_difference,← e1,← e0,← vertical_sub h1 h0,vertical,norm_mul,expense,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hi := (decay (by linarith : 1 < 1+ε/2)).const_mul (45*B*(N:ℝ)^(σ+ε))
  have hm := left_integrand (τ.property.1.trans_lt hl) hu hp he hb (show 1 ≤ (N:ℝ) by exact_mod_cast hn)
  rw [Nat.cast_succ]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall hm)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

theorem contour_estimate {F : ℂ → ℂ} {a : ℕ → ℂ} {μ : ℂ} (h : Continuation τ F a μ)
    {α : ℝ} (hl : τ.val < α) (hu : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖Steps.Inverse.pref a n - μ*n‖ ≤ C * (n:ℝ)^α := by
  have ht := τ.property.1
  obtain ⟨σ,hσ,hα⟩ := exists_between hl
  obtain ⟨B,_,hb⟩ := h.2.2.2 σ hσ (hα.le.trans hu) ((α-σ)/2) (by linarith)
  refine ⟨|expense (α-σ) B| + ‖μ/2‖,by positivity,?_⟩
  intro n hn
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ := regular_estimate h hσ (hα.le.trans hu) (sub_pos.mpr hα) (by linarith) hb hn
  rw [add_sub_cancel] at h₂
  calc
    _ ≤ ‖Steps.Inverse.pref a n - μ*n + μ/2‖ + ‖μ/2‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le
        (Steps.Inverse.pref a n - μ*n + μ/2) (μ/2)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (h₂.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
        (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow h₁ (by linarith)))

end

end Steps.Contour
