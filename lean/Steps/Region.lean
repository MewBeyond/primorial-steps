import Steps.BaseBound
import Steps.DiscZero

/-! A uniform summable majorant on the half-strip. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse DirichletCharacter Finset
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

def region := {s : ℂ | 1/2 < s.re}

lemma region_open : IsOpen region := isOpen_lt continuous_const Complex.continuous_re

lemma extend_region {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f region)
    (hg : DifferentiableOn ℂ g region) (he : ∀ z : ℂ, 2 < z.re → f z = g z) :
    Set.EqOn f g region := by
  have h : (3:ℂ) ∈ region := by norm_num [region]
  have hc : IsPreconnected region := (convex_halfSpace_gt reCLM.isLinear (1/2)).isPreconnected
  refine (hf.analyticOnNhd region_open).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd region_open) hc h ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : 2 < (3:ℂ).re))] with s hs
  exact he s hs

def basis (n : ℕ) := wt (1/2) n

lemma basis_nn (n : ℕ) : 0 ≤ basis n := wt_nn _ _

lemma basis_sum : Summable basis := Real.summable_nat_rpow.mpr (by norm_num)

def massBound := ∑' n, basis n

lemma mass_nonneg : 0 ≤ massBound := tsum_nonneg basis_nn

lemma norm_of_series {f : ℕ → ℂ} {C : ℝ} (h : ∀ n, ‖f n‖ ≤ C * basis n) :
    ‖∑' n, f n‖ ≤ C * massBound := by
  have hu := basis_sum.mul_left C
  have hh : Summable fun n => ‖f n‖ := .of_nonneg_of_le (fun _ => norm_nonneg _) h hu
  apply (norm_tsum_le_tsum_norm hh).trans
  exact (hh.tsum_le_tsum h hu).trans_eq (by rw [tsum_mul_left]; rfl)

lemma kernel_uniform {s : ℂ} (hs : 1/2 < s.re) (n : ℕ) :
    ‖kernel n s‖ ≤ ‖s‖ * basis n := by
  by_cases hn : n = 0
  · rw [kernel,if_pos hn,norm_zero]
    exact mul_nonneg (norm_nonneg _) (basis_nn _)
  refine (kernel_bound hs le_rfl _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  · linarith

lemma strip_norm {s : ℂ} (hl : 1/2 < s.re) (hu : s.re ≤ 6) :
    ‖s‖ ≤ 6 * height s.im ∧ ‖s-1‖ ≤ 7 * height s.im := by
  have h := norm_le_abs_re_add_abs_im s
  rw [abs_of_pos (by linarith : 0 < s.re)] at h
  have ht := norm_sub_le s 1
  rw [norm_one] at ht
  unfold height
  constructor <;> linarith [abs_nonneg s.im]

end

end Steps.Contour
