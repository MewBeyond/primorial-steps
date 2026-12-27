import Steps.LawSandwich
import Mathlib.MeasureTheory.Function.Floor

/-! Chebyshev growth and monotonicity give a one-sided modulus of continuity. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

def partialSum (f : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Finset.Icc 1 n, f k

def profile (f : ℕ → ℝ) (u : ℝ) :=
  partialSum f ⌊Real.exp u⌋₊ * Real.exp (-u)

def discrepancy (f : ℕ → ℝ) (d u : ℝ) :=
  if 0 < u then profile f u - d else 0

variable {f : ℕ → ℝ} {C : ℝ}

lemma meas_profile (f : ℕ → ℝ) : Measurable (profile f) :=
  ((measurable_of_countable (f:=partialSum f)).comp
    Real.continuous_exp.measurable.nat_floor).mul measurable_id.neg.exp

lemma meas_discrepancy (f : ℕ → ℝ) (d : ℝ) : Measurable (discrepancy f d) :=
  Measurable.ite measurableSet_Ioi ((meas_profile f).sub measurable_const) measurable_const

lemma profile_le (hf : ∀ n, 0 ≤ f n) (hc : 0 ≤ C)
    (hu : ∀ n, partialSum f n ≤ C*n) (u : ℝ) :
    0 ≤ profile f u ∧ profile f u ≤ C := by
  have hp : 0 ≤ partialSum f ⌊Real.exp u⌋₊ := Finset.sum_nonneg fun i _ => hf i
  refine ⟨mul_nonneg hp (Real.exp_pos _).le,?_⟩
  have hh := (hu _).trans (mul_le_mul_of_nonneg_left
    (Nat.floor_le (Real.exp_pos u).le) hc)
  rw [profile,Real.exp_neg,← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hh

lemma disc_bound (hf : ∀ n, 0 ≤ f n) (hc : 0 ≤ C)
    (hu : ∀ n, partialSum f n ≤ C*n) (d u : ℝ) :
    |discrepancy f d u| ≤ C + |d| := by
  unfold discrepancy
  split
  · obtain ⟨h1,h2⟩ := profile_le hf hc hu u
    exact (abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg h1]) le_rfl)
  rw [abs_zero]
  positivity

lemma scale_increase (hf : ∀ n, 0 ≤ f n) (hc : 0 ≤ C)
    (hu : ∀ n, partialSum f n ≤ C*n) (x y : ℝ) (hxy : x ≤ y) :
    profile f x ≤ profile f y + C * (y-x) := by
  have hm : partialSum f ⌊Real.exp x⌋₊ ≤ partialSum f ⌊Real.exp y⌋₊ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl
      (Nat.floor_mono (Real.exp_le_exp.mpr hxy))) (fun k _ _ => hf k)
  have hg : profile f x * Real.exp (x-y) ≤ profile f y := by
    rw [profile,profile,mul_assoc,← Real.exp_add,show -x+(x-y) = -y by ring]
    exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
  obtain ⟨hl,hr⟩ := profile_le hf hc hu x
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) hl,
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hxy)]

lemma disc_narrow (hf : ∀ n, 0 ≤ f n) (hc : 0 ≤ C)
    (hu : ∀ n, partialSum f n ≤ C*n) (d : ℝ) : Narrow (discrepancy f d) := by
  intro ε he
  refine ⟨ε/(2*(C+1)),by positivity,?_⟩
  intro x y hx hxy hy
  rw [discrepancy,if_pos hx,discrepancy,if_pos (hx.trans_le hxy)]
  have hv : y-x ≤ ε/(C+1) := by linarith [show 2*(ε/(2*(C+1))) = ε/(C+1) by field_simp]
  rw [le_div_iff₀ (by positivity : 0 < C+1)] at hv
  linarith [scale_increase hf hc hu x y hxy]

end

end Steps.PrimeLaw
