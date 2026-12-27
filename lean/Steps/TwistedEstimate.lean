import Steps.CharacterBounds
import Steps.DifferenceIntegral

/-! The pointwise von Mangoldt estimate at each character. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse DirichletCharacter Finset
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

variable {τ : Line} {q : ℕ} [NeZero q]

lemma quotient_continuation (h : RightOf τ q) (χ : DirichletCharacter ℂ q) :
    Continuation τ (quotient χ) (↗χ * ↗Λ) (residue χ) := by
  have hd := adjusted_entire χ
  refine ⟨fun _ hs => LSeriesSummable_twist_vonMangoldt _ (by linarith),
    fun _ hs => quotient_eq χ (by linarith),?_,?_⟩
  · intro s hs
    have hder := ((hd.differentiableOn.analyticOnNhd isOpen_univ).deriv s
      (Set.mem_univ s)).differentiableAt
    exact hder.neg.div (hd s) (adjusted_ne h χ s hs)
  · exact slow_log (fun s _ => hd s) (adjusted_ne h χ) (adjusted_size χ) (adjusted_base χ)

theorem twist_bound (h : RightOf τ q) (χ : DirichletCharacter ℂ q)
    {α : ℝ} (hl : τ.val < α) (hu : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ‖pref (↗χ * ↗Λ) n - residue χ * n‖ ≤ C * (n:ℝ)^α :=
  contour_estimate (quotient_continuation h χ) hl hu

end

end Steps.Contour
