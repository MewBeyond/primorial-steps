import Steps.LineZeros
import Steps.TwistedEstimate

/-! A Perron line to the right of a family's supremum, including supremum one. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour
open scoped Classical BigOperators ComplexConjugate

noncomputable section

open DirichletCharacter
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

variable {S : Set ℕ} {q : ℕ} [NeZero q]

lemma edge_adjusted (hq : q ∈ S) (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hs : edge S < s.re) : adjusted χ s ≠ 0 := by
  rcases lt_or_ge (edge S) 1 with hu|hu
  · let τ : Line := ⟨edge S,edge_lower S,hu⟩
    exact adjusted_ne (free_of_edge hq (τ:=τ) le_rfl) χ s hs
  have h1 := hu.trans_lt hs
  have he : s ≠ 1 := fun e => by simp [e] at h1
  have hn := LFunction_ne_zero_of_one_le_re χ (Or.inr he) h1.le
  by_cases hc : χ = 1
  · subst χ
    rw [adjusted_principal he]
    exact mul_ne_zero (sub_ne_zero.mpr he) hn
  rw [adjusted,if_neg hc]
  exact hn

theorem edge_window (hq : q ∈ S) (χ : DirichletCharacter ℂ q) {σ : ℝ} (hl : edge S < σ) :
    Window σ (quotient χ) (↗χ * ↗Λ) (residue χ) := by
  have hd := adjusted_entire χ
  refine ⟨fun _ hs => LSeriesSummable_twist_vonMangoldt _ (by linarith),
    fun _ hs => quotient_eq χ (by linarith),?_,?_⟩
  · intro s hs
    have hder := ((hd.differentiableOn.analyticOnNhd isOpen_univ).deriv s
      (Set.mem_univ s)).differentiableAt
    exact hder.neg.div (hd s) (edge_adjusted hq χ s (hl.trans_le hs))
  · exact slow_above (edge_lower S) (edge_upper S) (fun s _ => hd s)
      (edge_adjusted hq χ) (adjusted_size χ) (adjusted_base χ) σ hl


end

end Steps.Sampling
