import Steps.LawPhase
import Steps.Vertical
import Steps.AbelWindow

/-! An integrable Fourier weight. Its dilations are ordered pointwise. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section

def density (η t : ℝ) := (height t)^(-(1+η))

def volumeW (η : ℝ) := ∫ t : ℝ, density η t

def oscillation (η x t : ℝ) := (density η t:ℂ)*wave (x*t)

def spectralWeight (η x : ℝ) := ∫ t : ℝ, oscillation η x t

lemma density_pos (η t : ℝ) : 0 < density η t := Real.rpow_pos_of_pos (ht_pos _) _

@[fun_prop] lemma density_cont (η : ℝ) : Continuous (density η) := by
  unfold density
  have hh : Continuous height := by unfold height; fun_prop
  exact hh.rpow_const fun t => Or.inl (ht_pos t).ne'

variable {η : ℝ}

lemma density_int (he : 0 < η) : Integrable (density η) :=
  decay (show 1 < 1+η by linarith)

lemma volumeW_nn (η : ℝ) : 0 ≤ volumeW η :=
  integral_nonneg fun t => (density_pos η t).le

lemma osc_norm (η x t : ℝ) : ‖oscillation η x t‖ = density η t := by
  rw [oscillation,norm_mul,norm_wave,mul_one,norm_real,Real.norm_of_nonneg (density_pos _ _).le]

lemma osc_int (he : 0 < η) (x : ℝ) : Integrable (oscillation η x) := by
  have hm : Continuous (oscillation η x) := by unfold oscillation; fun_prop
  exact (density_int he).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun t => (osc_norm η x t).le)

lemma spectral_bound (he : 0 < η) (x : ℝ) : ‖spectralWeight η x‖ ≤ volumeW η :=
  norm_integral_le_of_norm_le (density_int he) (Eventually.of_forall fun t => (osc_norm η x t).le)

lemma density_anti (he : 0 < η) {u t : ℝ} (ht : |u| ≤ |t|) :
    density η t ≤ density η u :=
  Real.rpow_le_rpow_of_nonpos (ht_pos _) (show height u ≤ height t by unfold height; linarith) (by linarith)

lemma integral_scaled (η x : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ, oscillation η x (a*t)) = (a:ℂ)⁻¹*spectralWeight η x := by
  rw [Measure.integral_comp_mul_left (oscillation η x),abs_of_pos (inv_pos.mpr ha),
    Complex.real_smul,ofReal_inv,spectralWeight]

lemma density_scaled (η : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ, density η (a*t)) = a⁻¹*volumeW η := by
  rw [Measure.integral_comp_mul_left (density η),abs_of_pos (inv_pos.mpr ha),
    smul_eq_mul,volumeW]

end

end Steps.Sampling
