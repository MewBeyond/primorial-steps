import Steps.AbelLimit
import Steps.LocalZero
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Detection of zeros by dilated logarithmic derivatives at all multiples of a modulus. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open scoped LSeries.notation ArithmeticFunction.vonMangoldt
open DirichletCharacter Steps.Slope

def RightOf (τ : Line) (q : ℕ) [NeZero q] :=
  ∀ χ : DirichletCharacter ℂ q, ∀ z : ℂ, τ.val < z.re → z.re < 1 → LFunction χ z ≠ 0

abbrev RightFree (q : ℕ) [NeZero q] := RightOf mid q

lemma truncation_analytic {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℕ) (U : Set ℂ)
    (ho : IsOpen U) : AnalyticOnNhd ℂ (truncation χ b) U := by
  apply DifferentiableOn.analyticOnNhd _ ho
  apply DifferentiableOn.fun_sum
  intro j hj z _
  refine DifferentiableAt.differentiableWithinAt ?_
  have hn : (j : ℂ) ≠ 0 := by exact_mod_cast (mem_units.mp hj).1.ne'
  exact (differentiableAt_const _).mul (differentiableAt_id.neg.const_cpow (Or.inl hn))

variable {τ : Line}

lemma dirichlet_identity {q b : ℕ} [NeZero b] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ b) (μ : ℂ)
    (he : Beyond τ (err (combined χ b (↗ψ * ↗Λ)) μ)) {s : ℂ} (hs : 2 < s.re) :
    truncation χ b s * deriv (LFunction ψ) s =
      -(transform (err (combined χ b (↗ψ * ↗Λ)) μ) s + μ * riemannZeta s) * LFunction ψ s := by
  have hh : 1 < s.re := by linarith
  rw [factorization χ b _ μ he hs (LSeriesSummable_twist_vonMangoldt ψ hh),
      LSeries_twist_vonMangoldt_eq ψ hh,deriv_LFunction_eq_deriv_LSeries ψ hh,
      LFunction_eq_LSeries ψ hh]
  have hn := LSeries_ne_zero_of_one_lt_re ψ hh
  field_simp

lemma detects_zero {q b : ℕ} [NeZero b] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ b) (μ : ℂ)
    (he : Beyond τ (err (combined χ b (↗ψ * ↗Λ)) μ))
    {z : ℂ} (hl : τ.val < z.re) (hu : z.re < 1) (ht : truncation χ b z ≠ 0) :
    LFunction ψ z ≠ 0 := by
  obtain ⟨U,a,ho,hp,hz,ha,har,hU⟩ := tilted hl hu
  have hf : AnalyticOnNhd ℂ (LFunction ψ) U :=
    DifferentiableOn.analyticOnNhd (fun w hw =>
      (differentiableAt_LFunction ψ w (Or.inl (hU w hw).2)).differentiableWithinAt) ho
  let E := err (combined χ b (↗ψ * ↗Λ)) μ
  have hg : AnalyticOnNhd ℂ (fun w => -(transform E w + μ * riemannZeta w)) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) ho
    exact ((transform_diff he (hU w hw).1).add
      ((differentiableAt_riemannZeta (hU w hw).2).const_mul μ)).neg.differentiableWithinAt
  have hn : LFunction ψ a ≠ 0 := by
    rw [LFunction_eq_LSeries ψ (by linarith : 1 < a.re)]
    exact LSeries_ne_zero_of_one_lt_re ψ (by linarith)
  refine no_cancellation ho hp hz ha hf hg (truncation_analytic χ b U ho) hn ht ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem har] with w hw
  exact dirichlet_identity χ ψ μ he hw

theorem analytic_converse {q : ℕ} [NeZero q]
    (h : ∀ (χ : DirichletCharacter ℂ q) b, 0 < b → ∀ hqb : q ∣ b,
      ∃ μ, Moment (err (combined χ b (↗(changeLevel hqb χ) * ↗Λ)) μ)) :
    RightFree q := by
  intro χ z hl hu he
  change 1/2 < z.re at hl
  obtain ⟨b,hb,hqb,ht⟩ := detects (NeZero.pos q) χ (s:=z) (by linarith)
  haveI : NeZero b := ⟨hb.ne'⟩
  obtain ⟨μ,hm⟩ := h χ b hb hqb
  have hx : z ≠ 1 := fun h0 => by simp [h0] at hu
  apply detects_zero χ (changeLevel hqb χ) μ hm hl hu ht
  rw [LFunction_changeLevel hqb χ (Or.inr hx),he,zero_mul]

end

end Steps.Inverse
