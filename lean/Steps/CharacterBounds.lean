import Steps.RegularL

/-! Growth, nonvanishing and the right-line logarithmic derivative. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse DirichletCharacter Finset
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

variable {q : ℕ} [NeZero q]

theorem adjusted_size (χ : DirichletCharacter ℂ q) : PolynomialSize (adjusted χ) := by
  obtain ⟨K,hK,hk⟩ := regular_part_bound χ
  by_cases hc : χ = 1
  · obtain ⟨C,_,hC⟩ := reg_size
    refine ⟨max 1 (7*K+‖meanValue χ‖*C),le_max_left _ _,?_⟩
    intro s hl hu
    have he := mean_continued χ (show s ∈ region from hl)
    simp only [full,if_pos hc] at he
    rw [he]
    refine (norm_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sq_nonneg _)))
    rw [norm_mul,norm_mul]
    have hh := ht_pos s.im
    have h₁ := mul_le_mul (strip_norm hl hu).2 (hk s hl hu)
      (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (hC s hl hu) (norm_nonneg (meanValue χ))
    linarith
  · refine ⟨max 1 K,le_max_left _ _,?_⟩
    intro s hl hu
    rw [nonprincipal_growth hc (show s ∈ region from hl)]
    have hh := ht_ge s.im
    exact (hk s hl hu).trans (mul_le_mul (le_max_right _ _)
      (by nlinarith) (ht_pos _).le (hK.trans (le_max_right _ _)))

variable {τ : Line}

lemma right_nonzero (h : RightOf τ q) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : τ.val < s.re) (hp : χ ≠ 1 ∨ s ≠ 1) : LFunction χ s ≠ 0 := by
  rcases lt_or_ge s.re 1 with hu|hu
  · exact h χ s hs hu
  · exact LFunction_ne_zero_of_one_le_re χ hp hu

lemma adjusted_ne (h : RightOf τ q) (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hs : τ.val < s.re) : adjusted χ s ≠ 0 := by
  by_cases hc : χ = 1
  · subst χ
    by_cases he : s = 1
    · rw [he,adjusted,if_pos rfl]
      exact LFunctionTrivChar₁_apply_one_ne_zero q
    rw [adjusted_principal he]
    exact mul_ne_zero (sub_ne_zero.mpr he) (right_nonzero h _ hs (Or.inr he))
  · rw [adjusted,if_neg hc]
    exact right_nonzero h _ hs (Or.inl hc)

def quotient (χ : DirichletCharacter ℂ q) (s : ℂ) := -deriv (adjusted χ) s / adjusted χ s

lemma quotient_eq (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    quotient χ s = LSeries (↗χ * ↗Λ) s - residue χ/(s-1) := by
  have he : s ≠ 1 := fun e => by simp [e] at hs
  rw [quotient,LSeries_twist_vonMangoldt_eq χ hs,← deriv_LFunction_eq_deriv_LSeries χ hs,
    ← LFunction_eq_LSeries χ hs]
  by_cases hc : χ = 1
  · subst χ
    rw [residue,if_pos rfl,adjusted_principal he,adjusted,if_pos rfl,
      deriv_LFunctionTrivChar₁_apply_of_ne_one q he,LFunctionTrivChar]
    have hn := LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ q) (Or.inr he) hs.le
    have hh := sub_ne_zero.mpr he
    field_simp
    ring
  · simp [residue,adjusted,hc]

end

end Steps.Contour
