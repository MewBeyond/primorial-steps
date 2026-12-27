import Steps.ContourBand

/-! Complementary estimates for the consecutive difference of Perron weights. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

lemma weight_deriv {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun y : ℝ => weight y s) ((x:ℂ)^s / s) x := by
  have h := re_add_ne hs
  have he : (fun y : ℝ => weight y s) =
      (fun y : ℝ => (y:ℂ)^(s+1)/(s+1)/s) := by
    funext y
    by_cases hy : y = 0
    · simp [hy,weight,Complex.zero_cpow h]
    rw [weight,denom,cpow_add _ _ (ofReal_ne_zero.mpr hy),cpow_one]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  exact (hasDerivAt_ofReal_cpow_const' hx.ne' (r:=s)
    (fun e => h (add_eq_zero_iff_eq_neg.mpr e))).div_const s

lemma doubled {x y σ : ℝ} (hx : 1 ≤ x) (hy : y ∈ Set.Icc x (x+1))
    (hl : 0 < σ) (hu : σ ≤ 1) : y^σ ≤ 2*x^σ := by
  have hp : 0 < x := by linarith
  refine (Real.rpow_le_rpow (hp.trans_le hy.1).le (show y ≤ 2*x by linarith [hy.2]) hl.le).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hu) (by positivity)

lemma difference_low {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hl : 1/2 < s.re) (hu : s.re ≤ 1) :
    ‖weight (x+1) s - weight x s‖ ≤ 6*x^s.re / height s.im := by
  have hp : 0 < x := by linarith
  have hs : 0 < s.re := by linarith
  have h₁ := norm_pos_iff.mpr (re_ne hs)
  have h₂ := ht_pos s.im
  let K := Set.Icc x (x+1)
  have hd : ∀ y ∈ K, HasDerivWithinAt (fun u => weight u s) ((y:ℂ)^s/s) K y :=
    fun _ hy => (weight_deriv (hp.trans_le hy.1) hs).hasDerivWithinAt
  have hb : ∀ y ∈ K, ‖(y:ℂ)^s/s‖ ≤ 6*x^s.re / height s.im := by
    intro y hy
    rw [norm_div,norm_cpow_eq_rpow_re_of_pos (hp.trans_le hy.1)]
    apply (div_le_div_iff₀ h₁ h₂).mpr
    refine (mul_le_mul (doubled hx hy hs hu) (ht_le hl.le) h₂.le (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
    (Set.left_mem_Icc.mpr (by linarith : x ≤ x+1)) (Set.right_mem_Icc.mpr (by linarith))
  simpa using hv

lemma difference_high {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hl : 1/2 < s.re) (hu : s.re ≤ 1) :
    ‖weight (x+1) s - weight x s‖ ≤ 45*x^s.re * x / (height s.im)^2 := by
  have hp : 0 < x := by linarith
  have hs : 0 < s.re := by linarith
  have h₁ := doubled hx (Set.right_mem_Icc.mpr (by linarith : x ≤ x+1)) hs hu
  have h₂ := mul_le_mul (by linarith : x+1 ≤ 2*x) h₁ (by positivity) (by positivity)
  apply (norm_sub_le _ _).trans
  rw [weight_norm (by linarith),weight_norm hp,← add_mul]
  have hd := denom_bound hl.le
  rw [Real.rpow_neg (ht_pos _).le,Real.rpow_two] at hd
  refine (mul_le_mul (add_le_add_right h₂ (x*x^s.re)) hd (norm_nonneg _)
    (by positivity)).trans ?_
  exact le_of_eq (by ring)

end

end Steps.Contour
