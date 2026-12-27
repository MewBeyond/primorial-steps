import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

/-! A weighted first moment supplies an analytic Abel transform. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def wt (σ : ℝ) (n : ℕ) := (n : ℝ)^(-σ - 1)

lemma wt_nn (σ : ℝ) (n : ℕ) : 0 ≤ wt σ n := Real.rpow_nonneg (by positivity) _

/-- The open half-plane under study starts at any real abscissa from
    one half up to, but not including, one. -/
abbrev Line := Set.Ico (1/2:ℝ) 1

def mid : Line := ⟨1/2,le_rfl,by norm_num⟩

def Beyond (τ : Line) {V : Type*} [Norm V] (E : ℕ → V) :=
  ∀ σ : ℝ, τ.val < σ → Summable fun n => ‖E n‖ * wt σ n

abbrev Moment {V : Type*} [Norm V] (E : ℕ → V) := Beyond mid E

def kernel (n : ℕ) (s : ℂ) :=
  if n = 0 then 0 else (n : ℂ)^(-s) - (↑(n+1) : ℂ)^(-s)

def transform (E : ℕ → ℂ) (s : ℂ) := ∑' n, E n * kernel n s

lemma kernel_bound {σ : ℝ} (hσ : 1/2 < σ) {s : ℂ} (hs : σ ≤ s.re) (n : ℕ) :
    ‖kernel n s‖ ≤ ‖s‖ * wt σ n := by
  by_cases hn : n = 0
  · simp only [kernel,if_pos hn,norm_zero]
    exact mul_nonneg (norm_nonneg _) (wt_nn _ _)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hp : 0 < (n : ℝ) := by linarith
  have hs' : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    simp [this] at hs
    linarith
  let I := Set.Icc (n : ℝ) (↑(n+1) : ℝ)
  have hu : (n : ℝ) ≤ (↑(n+1) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hd : ∀ x ∈ I, HasDerivWithinAt (fun y : ℝ => (y : ℂ)^(-s))
      (-s * (x : ℂ)^(-s-1)) I x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (hp.trans_le hx.1).ne' hs').hasDerivWithinAt
  have hb : ∀ x ∈ I, ‖-s * (x : ℂ)^(-s-1)‖ ≤ ‖s‖ * wt σ n := by
    intro x hx
    rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (hp.trans_le hx.1),
        Complex.sub_re,Complex.neg_re,Complex.one_re]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos hp hx.1
      (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith))) (norm_nonneg _)
  have hu' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_Icc _ _) (Set.right_mem_Icc.mpr hu) (Set.left_mem_Icc.mpr hu)
  simpa [kernel,hn,show (n : ℝ) - ((n : ℝ)+1) = -1 by ring] using hu'

variable {τ : Line}

lemma kernel_summable {E : ℕ → ℂ} (h : Beyond τ E) {s : ℂ} (hs : τ.val < s.re) :
    Summable fun n => E n * kernel n s := by
  apply Summable.of_norm_bounded ((h _ hs).mul_right ‖s‖)
  intro n
  rw [norm_mul,mul_assoc,mul_comm (wt s.re n)]
  exact mul_le_mul_of_nonneg_left (kernel_bound (τ.property.1.trans_lt hs) le_rfl n) (norm_nonneg _)

lemma transform_diff {E : ℕ → ℂ} (h : Beyond τ E) {s : ℂ} (hs : τ.val < s.re) :
    DifferentiableAt ℂ (transform E) s := by
  obtain ⟨σ,hσ,hσs⟩ := exists_between hs
  let U := {z : ℂ | σ < z.re ∧ ‖z‖ < ‖s‖+1}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hm : s ∈ U := ⟨hσs,by linarith⟩
  have hf : ∀ n, DifferentiableOn ℂ (fun z => E n * kernel n z) U := by
    intro n z _
    by_cases hn : n = 0
    · simp only [kernel,if_pos hn,mul_zero]
      exact differentiableWithinAt_const _
    · simp only [kernel,if_neg hn]
      apply DifferentiableAt.differentiableWithinAt
      exact (differentiableAt_const _).mul
        ((differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast hn))).sub
          (differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))))
  have bd : ∀ n, ∀ z ∈ U, ‖E n * kernel n z‖ ≤ ‖E n‖ * wt σ n * (‖s‖+1) := by
    intro n z hz
    rw [norm_mul,mul_assoc,mul_comm (wt σ n)]
    exact mul_le_mul_of_nonneg_left ((kernel_bound (τ.property.1.trans_lt hσ) hz.1.le n).trans
      (mul_le_mul_of_nonneg_right hz.2.le (wt_nn _ _))) (norm_nonneg _)
  exact (Complex.differentiableOn_tsum_of_summable_norm
    ((h σ hσ).mul_right (‖s‖+1)) hf ho bd).differentiableAt (ho.mem_nhds hm)

end

end Steps.Inverse
