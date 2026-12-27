import Steps.MeshAmplitude

/-! Small correlations when one endpoint is moved and the other endpoint is far away. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section

variable {η σ N K x y z e : ℝ}

lemma gram_far (hη : 0 < η) (hs : 0 < σ) (hu : σ ≤ 2)
    (hN : 0 < N) (hK : 1 ≤ K) (hp : 0 ≤ e) (he : e ≤ 1)
    (hx : Inside N K x) (hy : Inside N K y) (hz : Inside N K z)
    (hxy : |x-y| ≤ N*e^2) (hxz : N*e ≤ |x-z|) :
    ‖gram η σ x z-gram η σ y z‖ ≤ (8+4*K)*e*((K*N)^σ)^2*volumeW η := by
  let A := (K*N)^σ
  let w := spectralWeight η (Real.log x-Real.log z)
  let v := spectralWeight η (Real.log y-Real.log z)
  have hm := volumeW_nn η
  have hk := zero_lt_one.trans_le hK
  have ha : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hy' := hy.pos hN
  have hz' := hz.pos hN
  have hw : ‖w-v‖ ≤ 2*(2*K*e)*volumeW η :=
    relative_weight hη (by positivity) (relative_log hN hp hx hy hz hxy hxz)
  have H1 : ‖(↑((x^σ-y^σ)*z^σ:ℝ):ℂ)*w‖ ≤ 8*e*A*A*volumeW η := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hz'.le σ)]
    exact mul_le_mul (mul_le_mul (amplitude hs hu hN hp he hx hy hxy)
      (hz.upper hN hs.le) (by positivity) (by positivity)) (spectral_bound hη _)
        (norm_nonneg _) (by positivity)
  have H2 : ‖(↑(y^σ*z^σ:ℝ):ℂ)*(w-v)‖ ≤ A*A*(2*(2*K*e)*volumeW η) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul (hy.upper hN hs.le) (hz.upper hN hs.le)
      (by positivity) ha) hw (norm_nonneg _) (by positivity)
  have H3 : gram η σ x z - gram η σ y z =
      (↑((x^σ-y^σ)*z^σ:ℝ):ℂ)*w + (↑(y^σ*z^σ:ℝ):ℂ)*(w-v) := by
    rw [gram,gram,sub_mul,ofReal_sub]
    dsimp only [w,v]
    ring
  rw [H3]
  exact (norm_add_le _ _).trans ((add_le_add H1 H2).trans_eq (by dsimp [A]; ring))

end

end Steps.Sampling
