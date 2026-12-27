import Steps.MeshDilation

/-! Correlation of two complex powers after logarithmic rescaling. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section

def node (σ x t : ℝ) := ((x^σ:ℝ):ℂ) * wave (Real.log x*t)

lemma node_norm (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    ‖node σ x t‖ = x^σ := by
  rw [node,norm_mul,norm_wave,mul_one,norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hx _)]

lemma node_cpow (σ : ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    node σ x t = (x:ℂ)^(ray σ t) := by
  rw [node,wave,Complex.ofReal_cpow hx.le,ray,cpow_add _ _ (ofReal_ne_zero.mpr hx.ne')]
  congr 1
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),← ofReal_log hx.le,
    ofReal_mul,mul_assoc]

lemma node_cont (σ x : ℝ) : Continuous (node σ x) := by unfold node; fun_prop

lemma node_pair (σ x y t : ℝ) :
    node σ x t * conj (node σ y t) =
      (↑(x^σ*y^σ:ℝ):ℂ) * wave ((Real.log x-Real.log y)*t) := by
  have hv : conj (wave (Real.log y*t)) = wave (-(Real.log y*t)) := by
    rw [wave,wave,← Complex.exp_conj,map_mul,conj_ofReal,conj_I,ofReal_neg,neg_mul,mul_neg]
  rw [node,node,map_mul,conj_ofReal,hv,ofReal_mul,sub_mul,sub_eq_add_neg,wave_add]
  ring

def pair (η σ x y t : ℝ) := (density η t:ℂ) * (node σ x t * conj (node σ y t))

def gram (η σ x y : ℝ) :=
  (↑(x^σ*y^σ:ℝ):ℂ)*spectralWeight η (Real.log x-Real.log y)

lemma pair_eq (η σ x y : ℝ) :
    pair η σ x y = fun t =>
      (↑(x^σ*y^σ:ℝ):ℂ) * oscillation η (Real.log x-Real.log y) t := by
  funext t
  rw [pair,node_pair,oscillation,mul_left_comm]

lemma pair_int {η : ℝ} (he : 0 < η) (σ x y : ℝ) : Integrable (pair η σ x y) := by
  rw [pair_eq]
  exact (osc_int he _).const_mul _

lemma pair_integral (η σ x y : ℝ) : (∫ t, pair η σ x y t) = gram η σ x y := by
  rw [pair_eq,integral_const_mul,gram,spectralWeight]

end

end Steps.Sampling
