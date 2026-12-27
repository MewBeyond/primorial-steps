import Steps.DiscZero
import Mathlib.NumberTheory.LSeries.Positivity

/-! A local form of Landau's argument, applied later to every finite tail. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open scoped ComplexOrder

def subdisc (τ : Line) := Metric.ball centerPoint (5/4-τ.val)

lemma subdisc_subset (τ : Line) : subdisc τ ⊆ disc :=
  Metric.ball_subset_ball (by linarith [τ.property.1])

lemma inside_subdisc {τ : Line} {s : ℂ} (hs : s ∈ subdisc τ) : τ.val < s.re := by
  have hx : ‖s - centerPoint‖ < 5/4-τ.val := by
    simpa [subdisc,Metric.mem_ball,dist_eq_norm] using hs
  have hm := (Complex.abs_re_le_norm _).trans_lt hx
  rw [abs_lt,Complex.sub_re,centerPoint,Complex.ofReal_re] at hm
  linarith

variable {τ : Line}

lemma real_subdisc {σ : ℝ} (hl : τ.val < σ) (hu : σ ≤ 1) : (σ : ℂ) ∈ subdisc τ := by
  rw [subdisc,Metric.mem_ball,dist_eq_norm,centerPoint,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_lt]
  constructor <;> linarith

lemma tail_nonnegative {a : ℕ → ℂ} (ha : 0 ≤ a)
    (hor : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F (subdisc τ))
    (he : F =ᶠ[𝓝 centerPoint] LSeries a) {σ : ℝ} (hl : τ.val < σ) (hu : σ ≤ 1) :
    0 ≤ F σ := by
  have hb : LSeries.abscissaOfAbsConv a ≤ (1:ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => hor x hx
  have hx : LSeries.abscissaOfAbsConv a < ((5/4:ℝ) : EReal) :=
    hb.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))
  have hr : DifferentiableOn ℂ (fun z => F (-z)) (Metric.ball (-centerPoint) (5/4-τ.val)) := by
    refine hf.comp differentiable_neg.differentiableOn ?_
    intro z hz
    rw [subdisc,Metric.mem_ball,← dist_neg_neg (-z) centerPoint,neg_neg]
    exact hz
  have hder : ∀ n, 0 ≤ iteratedDeriv n (fun z => F (-z)) (-centerPoint) := by
    intro n
    rw [iteratedDeriv_comp_neg,neg_neg,smul_eq_mul,he.iteratedDeriv_eq n]
    exact LSeries.iteratedDeriv_alternating ha hx n
  have hs : (σ:ℂ) ≤ centerPoint := by
    unfold centerPoint
    exact_mod_cast (show σ ≤ 5/4 by linarith)
  have hm : -(σ:ℂ) ∈ Metric.ball (-centerPoint) (5/4-τ.val) := by
    rw [Metric.mem_ball,dist_neg_neg]
    exact real_subdisc hl hu
  simpa only [neg_neg] using hr.nonneg_of_iteratedDeriv_nonneg hder (neg_le_neg hs) hm

def tail (a : ℕ → ℂ) (N n : ℕ) := if N ≤ n then a n else 0

def sectionSum (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :=
  ∑ i ∈ range N, LSeries.term a s i

lemma tail_conv {a : ℕ → ℂ} {s : ℂ} (hc : LSeriesSummable a s) (N : ℕ) :
    LSeriesSummable (tail a N) s := by
  apply LSeriesSummable.congr' s _ hc
  filter_upwards [eventually_ge_atTop N] with i hi
  simp [tail,hi]

lemma section_entire (a : ℕ → ℂ) (N : ℕ) : Differentiable ℂ (sectionSum a N) := by
  apply Differentiable.fun_sum
  intro i _
  by_cases hi : i = 0
  · simp [hi]
  have hn : (i : ℂ) ≠ 0 := by exact_mod_cast hi
  simp only [LSeries.term_of_ne_zero hi]
  intro z
  exact (differentiableAt_const _).div (differentiableAt_id.const_cpow (Or.inl hn))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hn))

lemma tail_eq {a : ℕ → ℂ} {s : ℂ} (hc : LSeriesSummable a s) (N : ℕ) :
    LSeries a s - sectionSum a N s = LSeries (tail a N) s := by
  have hh : Summable (LSeries.term (tail a N) s) := tail_conv hc N
  have ht : Summable (LSeries.term a s) := hc
  rw [LSeries,LSeries,← ht.sum_add_tsum_nat_add N,← hh.sum_add_tsum_nat_add N,sectionSum]
  rw [sum_eq_zero (s:=range N) (f:=LSeries.term (tail a N) s) (fun n hn => by
    simp [LSeries.term_def,tail,not_le.mpr (mem_range.mp hn)]),zero_add,add_sub_cancel_left]
  refine tsum_congr fun n => ?_
  simp [LSeries.term_def,tail]

/-- Positivity of all finite tails propagates absolute convergence to the disk's
    real interval, without a growth bound on the continuation. -/
theorem disc_landau {a : ℕ → ℂ} (ha : 0 ≤ a)
    (hc : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F (subdisc τ))
    (he : F =ᶠ[𝓝 centerPoint] LSeries a) {σ : ℝ} (hl : τ.val < σ) :
    LSeriesSummable a σ := by
  rcases lt_or_ge 1 σ with hu|hu
  · exact hc _ hu
  apply summable_norm_iff.mp
  refine summable_of_sum_range_le (c:=(F σ).re) (fun n => norm_nonneg _) ?_
  intro N
  have ha' : 0 ≤ tail a N := by
    intro i
    change 0 ≤ tail _ _ _
    unfold tail
    split
    · exact ha i
    · exact le_rfl
  have hid : (fun z => F z - sectionSum a N z) =ᶠ[𝓝 centerPoint] LSeries (tail a N) := by
    filter_upwards [he,Complex.continuous_re.continuousAt.eventually (lt_mem_nhds center_re)]
      with z hz h
    rw [hz,tail_eq (hc z h)]
  have ht : sectionSum a N σ ≤ F σ := sub_nonneg.mp <|
    tail_nonnegative ha' (fun s hs => tail_conv (hc s hs) N)
      (hf.sub (section_entire a N).differentiableOn) hid hl hu
  have hy := (Complex.le_def.mp ht).1
  rw [sectionSum,Complex.re_sum] at hy
  refine le_trans (sum_le_sum fun n _ => ?_) hy
  have hnorm := congrArg Complex.re (Complex.norm_of_nonneg' (LSeries.term_nonneg (ha n) σ))
  exact le_of_eq hnorm

end

end Steps.Inverse
