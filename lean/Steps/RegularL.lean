import Steps.CenteredPeriod

/-! Remove exactly the principal pole. The mean coefficient vanishes in the
    nonprincipal case by evaluation of an analytic identity at one. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse DirichletCharacter Finset
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

variable {q : ℕ} [NeZero q]

def adjusted (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ q else LFunction χ

def residue (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then 1 else 0

lemma adjusted_entire (χ : DirichletCharacter ℂ q) : Differentiable ℂ (adjusted χ) := by
  unfold adjusted
  split
  · exact differentiable_LFunctionTrivChar₁ q
  · exact differentiable_LFunction (by assumption)

lemma adjusted_principal {s : ℂ} (h : s ≠ 1) :
    adjusted (1 : DirichletCharacter ℂ q) s = (s-1)*LFunctionTrivChar q s := by
  simp [adjusted,LFunctionTrivChar₁,h]

def full (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then adjusted χ else fun s => (s-1)*LFunction χ s

lemma full_entire (χ : DirichletCharacter ℂ q) : Differentiable ℂ (full χ) := by
  unfold full
  split
  · exact adjusted_entire χ
  · exact (differentiable_id.sub_const _).mul (differentiable_LFunction (by assumption))

lemma full_eq (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    full χ s = (s-1)*LFunction χ s := by
  by_cases h : χ = 1
  · rw [h,full,if_pos rfl,adjusted_principal hs]
  · simp [full,h]

lemma mean_continued (χ : DirichletCharacter ℂ q) :
    Set.EqOn (full χ) (fun s => (s-1)*regularPart χ s + meanValue χ * regZeta s) region := by
  apply extend_region (full_entire χ).differentiableOn
    (((differentiableOn_id.sub_const _).mul (regular_part_diff χ)).add
      (reg_entire.differentiableOn.const_mul _))
  intro s hs
  have h : s ≠ 1 := fun e => by simp [e] at hs
  simp only [Pi.add_apply,Pi.mul_apply,id_eq]
  rw [full_eq _ h,← mean_identity χ hs,reg_eq h]
  ring

lemma mean_zero {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1) : meanValue χ = 0 := by
  have h := mean_continued χ (show (1:ℂ) ∈ region by norm_num [region])
  simpa [full,hc,reg_one] using h.symm

lemma nonprincipal_growth {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1) :
    Set.EqOn (adjusted χ) (regularPart χ) region := by
  apply extend_region (adjusted_entire χ).differentiableOn (regular_part_diff χ)
  intro z hz
  rw [adjusted,if_neg hc,← mean_identity χ hz,mean_zero hc,zero_mul,add_zero]

theorem adjusted_base (χ : DirichletCharacter ℂ q) : BaseSize (adjusted χ) := by
  intro s hs
  by_cases h : χ = 1
  · subst χ
    have he : s ≠ 1 := fun e => by simp [e] at hs
    have hp : 1 ≤ ‖s-1‖ := by
      have hh := re_le_norm (s-1)
      rw [sub_re,one_re,hs] at hh
      linarith
    rw [adjusted_principal he,norm_mul]
    exact (L_base (1 : DirichletCharacter ℂ q) s hs).trans
      (le_mul_of_one_le_left (norm_nonneg _) hp)
  · rw [adjusted,if_neg h]
    exact L_base χ s hs

end

end Steps.Contour
