import Steps.MeshMean
import Steps.MeshMoment

/-! Choose the line and the height weight with a fixed saving in the dyadic exponent. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


open scoped LSeries.notation ArithmeticFunction.vonMangoldt

def tiny (d : ℝ) (N : ℕ) := (N:ℝ)^(-d)

lemma tiny_range {d : ℝ} (hd : 0 < d) (hu : 2*d ≤ 1) {N : ℕ} (hN : 0 < N) :
    0 < tiny d N ∧ tiny d N ≤ 1 ∧ 1 ≤ (N:ℝ)*(tiny d N)^2 := by
  have hp : 0 < (N:ℝ) := by positivity
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  unfold tiny
  refine ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith),?_⟩
  rw [← Real.rpow_mul_natCast hp.le]
  convert Real.one_le_rpow hn (show 0 ≤ 1 + -d*(2:ℕ) by push_cast; linarith) using 1
  rw [Real.rpow_add hp,Real.rpow_one]

lemma merge_scale {K : ℝ} (hK : 1 ≤ K) (C β d : ℝ) {N : ℕ} (hN : 0 < N) :
    C * (N:ℝ)^(4*(d/16)) * budget N (β+d/4) K * tiny d N =
      C*K^(β+d/4)*(N:ℝ)^(1+(β-d/2)) := by
  have hp : 0 < (N:ℝ) := by positivity
  have hk := zero_lt_one.trans_le hK
  rw [budget,tiny,Real.mul_rpow hk.le hp.le]
  conv_rhs => rw [show 1+(β-d/2)=1+(4*(d/16)+(β+d/4)+ -d) by ring,
    Real.rpow_add hp,Real.rpow_one,Real.rpow_add hp,Real.rpow_add hp]
  ring

def RegularMesh (K d : ℝ) (x y : ℕ → ℕ) :=
  ∀ᶠ N : ℕ in atTop, Grid N K ((tiny d N)^2) x y

theorem window_transport {K d : ℝ} (hK : 1 ≤ K) (hd : 0 < d) (hu : 2*d ≤ 1)
    {x y : ℕ → ℕ} (hg : RegularMesh K d x y)
    {S : Set ℕ} {q : ℕ} [NeZero q] (hq : q ∈ S) (χ : DirichletCharacter ℂ q)
    {α : ℝ} (ha : 0 < α) (ht : edge S - d/2 < α) :
    Summable (fun i => ‖remainderAt (↗χ * ↗Λ) (residue χ) (x i) -
      remainderAt (↗χ * ↗Λ) (residue χ) (y i)‖ * wt α i) := by
  have hw := edge_window hq χ (σ:=edge S+d/4) (by linarith)
  obtain ⟨C,_,hc⟩ := window_mean hw (by linarith [edge_lower S])
    (by linarith [edge_upper S]) (η:=d/16) (by positivity) (by linarith) hK
  refine dyadic_at (C:=C*K^(edge S+d/4)) ha ht ?_
  filter_upwards [hg,eventually_gt_atTop (0:ℕ)] with N hn hp
  obtain ⟨hl,h₁,h₂⟩ := tiny_range hd hu hp
  exact (hc hp hl h₁ h₂ hn).trans_eq (merge_scale hK _ _ _ hp)

theorem transport {K d : ℝ} (hK : 1 ≤ K) (hd : 0 < d) (hu : 2*d ≤ 1)
    {x y : ℕ → ℕ} (hg : RegularMesh K d x y)
    {S : Set ℕ} {q : ℕ} [NeZero q] (hq : q ∈ S) (χ : DirichletCharacter ℂ q)
    {τ : Line} (ht : edge S - d/2 ≤ τ.val) :
    Beyond τ (fun i => remainderAt (↗χ * ↗Λ) (residue χ) (x i) -
      remainderAt (↗χ * ↗Λ) (residue χ) (y i)) := by
  intro σ hσ
  exact window_transport hK hd hu hg hq χ (by linarith [τ.property.1]) (ht.trans_lt hσ)


end

end Steps.Sampling
