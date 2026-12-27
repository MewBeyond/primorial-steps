import Steps.MeshTotal

/-! Unit averaging does not increase a uniform weighted square bound. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


abbrev Iu := Set.Ioc (0:ℝ) 1

lemma unit_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) :
    Integrable f (volume.restrict Iu) :=
  (hf.integrableOn_Icc (a:=0) (b:=1) (μ:=volume)).mono_set Set.Ioc_subset_Icc_self

lemma unit_const (c : ℝ) : (∫ _ in Iu, c) = c := by
  rw [setIntegral_const,Iu,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_smul]

lemma unit_square {f : ℝ → ℂ} (hf : Continuous f) :
    ‖∫ u in Iu, f u‖^2 ≤ ∫ u in Iu, ‖f u‖^2 := by
  let L := ∫ u in Iu, ‖f u‖
  have hL : ‖∫ u in Iu, f u‖ ≤ L := norm_integral_le_integral_norm _
  refine (pow_le_pow_left₀ (norm_nonneg _) hL 2).trans ?_
  have h := (unit_int hf.norm).const_mul (2*L)
  have hi := unit_int (hf.norm.pow 2)
  have hm := integral_mono h (hi.add (unit_int (continuous_const (y:=L^2))))
    (fun u => show 2*L*‖f u‖ ≤ ‖f u‖^2+L^2 by nlinarith [sq_nonneg (‖f u‖-L)])
  change (∫ u in Iu, 2*L*‖f u‖) ≤ ∫ u in Iu, ‖f u‖^2+L^2 at hm
  rw [integral_const_mul,integral_add hi (unit_int continuous_const),unit_const] at hm
  change 2*L*L ≤ _ at hm
  linarith

def blend (f : ℝ → ℝ → ℂ) (t : ℝ) := ∫ u in Iu, f t u

lemma blend_cont {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) :
    Continuous (blend f) := by
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=f) hf 0 1
  simpa only [blend,Iu,intervalIntegral.integral_of_le zero_le_one] using h

lemma unit_slice {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) (t : ℝ) :
    Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)


end

end Steps.Sampling
