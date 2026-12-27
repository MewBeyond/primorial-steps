import Steps.PrimitiveStrip

/-! The functional equation and the completed gamma factor give the other
    direction, including the exceptional point at level one. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open DirichletCharacter Complex

variable {q : ℕ} [NeZero q]

lemma gamma_exception (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 0 ∨ q ≠ 1)
    (h : gammaFactor χ s = 0) : s ∈ Int.cast '' trivialSet χ := by
  by_cases h₁ : q = 1
  · subst q
    have he : χ.Even := by
      unfold DirichletCharacter.Even
      rw [show (-1 : ZMod 1) = 1 by exact Subsingleton.elim _ _,map_one]
    rw [he.gammaFactor_def,Gammaℝ_eq_zero_iff] at h
    obtain ⟨n,rfl⟩ := h
    cases n with
    | zero => simp at hs
    | succ n =>
      rw [trivialSet,if_pos rfl]
      refine ⟨-2*(n+1:ℤ),⟨n,rfl⟩,?_⟩
      push_cast
      ring
  rw [trivialSet,if_neg h₁]
  rcases χ.even_or_odd with he|ho
  · rw [he.gammaFactor_def,Gammaℝ_eq_zero_iff] at h
    obtain ⟨n,rfl⟩ := h
    rw [if_neg he.not_odd]
    refine ⟨-2*(n:ℤ),⟨n,rfl⟩,?_⟩
    push_cast
    ring
  · rw [ho.gammaFactor_def,Gammaℝ_eq_zero_iff] at h
    obtain ⟨n,hn⟩ := h
    rw [if_pos ho]
    refine ⟨-2*(n:ℤ)-1,⟨n,rfl⟩,?_⟩
    push_cast
    linear_combination -hn

lemma right_at_all (h : DirichletStrip) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hl : 1/2 < s.re) (hs : s ≠ 1 ∨ q = 1 ∨ χ ≠ 1) : LFunction χ s ≠ 0 := by
  rcases hs with hs|he|hχ
  · exact Steps.Contour.right_nonzero (h q) χ hl (Or.inr hs)
  · subst q
    by_cases hz : s = 1
    · rw [hz,LFunction_modOne_eq]
      exact riemannZeta_ne_zero_of_one_le_re (by simp)
    exact Steps.Contour.right_nonzero (h 1) χ hl (Or.inr hz)
  exact Steps.Contour.right_nonzero (h q) χ hl (Or.inl hχ)

lemma reflected_zero {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive)
    {s : ℂ} (hz : LFunction χ s = 0) (hn : s ∉ Int.cast '' trivialSet χ)
    (hl : s.re < 1/2) : LFunction χ⁻¹ (1-s) = 0 := by
  have hs : s ≠ 0 ∨ q ≠ 1 := by
    by_contra! hu
    obtain ⟨rfl,rfl⟩ := hu
    rw [LFunction_modOne_eq,riemannZeta_zero] at hz
    norm_num at hz
  have hg : gammaFactor χ s ≠ 0 := fun he => hn (gamma_exception χ hs he)
  rw [LFunction_eq_completed_div_gammaFactor χ s hs,div_eq_zero_iff] at hz
  have he := hp.completedLFunction_one_sub (1-s)
  rw [sub_sub_cancel,hz.resolve_right hg] at he
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hc := (mul_eq_zero.mp he.symm).resolve_left
    (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hq)) (root_unit_nonzero hp))
  have hu : 1-s ≠ 0 := fun e => by
    have : s = 1 := (sub_eq_zero.mp e).symm
    norm_num [this] at hl
  rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ _ (Or.inl hu),hc,zero_div]

theorem strip_primitive (h : DirichletStrip) : PrimitiveGRH := by
  intro b hb χ hp s hz hn
  have hor : b = 1 ∨ χ ≠ 1 := or_iff_not_imp_left.mpr fun he hχ => he (primitive_principal hp hχ)
  rcases lt_trichotomy s.re (1/2) with hl|he|hu
  · have hm : 1/2 < (1-s).re := by rw [sub_re,one_re]; linarith
    have ho : b = 1 ∨ χ⁻¹ ≠ 1 := by simpa only [Ne,inv_eq_one] using hor
    exact (right_at_all h χ⁻¹ hm (Or.inr ho) (reflected_zero hp hz hn hl)).elim
  · exact he
  · exact (right_at_all h χ hu (Or.inr hor) hz).elim

theorem family_criterion {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) :
    Sparse κ ↔ PrimitiveGRH :=
  (sparse_equivalence hk).trans ⟨strip_primitive,primitive_strip⟩

end

end Steps.Inverse
