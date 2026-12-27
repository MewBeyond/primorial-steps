import Steps.MeshHigh

/-! A quadratic envelope with a break at frequency N squared. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


variable {N H K B a η z : ℝ}

lemma scale_sq (hN : 0 < N) (η : ℝ) : (N^2 : ℝ)^(2*η) = N^(4*η) := by
  rw [← Real.rpow_two,← Real.rpow_mul hN.le]
  ring_nf

lemma power_high (hN : 0 < N) (hH : N^2 ≤ H) (hu : 2*η ≤ 1) :
    H^(2*η)*N^2 ≤ H*N^(4*η) := by
  have hn : 0 < (N^2:ℝ) := by positivity
  have hh := hn.trans_le hH
  have hp := Real.rpow_le_rpow_of_nonpos hn hH (show 2*η-1 ≤ 0 by linarith)
  rw [Real.rpow_sub hh,Real.rpow_sub hn,Real.rpow_one,Real.rpow_one,scale_sq hN] at hp
  rw [div_le_div_iff₀ hh hn,mul_comm (N^(4*η))] at hp
  exact hp

lemma split_upper (hN : 0 < N) (hH : 0 < H) (hK : 1 ≤ K) (hB : 0 < B)
    (hp : 0 < a) (ha : 1 ≤ N*a) (hη : 0 < η) (hu : 2*η ≤ 1)
    (hz : 0 ≤ z) (hm : H*z ≤ 12*K*B*N) :
    H^(2*η)*z ≤ N^(4*η)*(12*K*(B*a) + z^2/(B*a)) := by
  have hk := zero_lt_one.trans_le hK
  have hb : 0 < B*a := by positivity
  rcases le_total H (N^2) with h|h
  · have hw := (Real.rpow_le_rpow hH.le h (by positivity : 0 ≤ 2*η)).trans_eq (scale_sq hN η)
    refine mul_le_mul hw ?_ hz (by positivity)
    have hl : z ≤ B*a + z^2/(B*a) := by
      rw [← sub_le_iff_le_add',le_div_iff₀ hb]
      nlinarith only [sq_nonneg (z-B*a),mul_nonneg hz hb.le]
    exact hl.trans (add_le_add
      (le_mul_of_one_le_left hb.le (by linarith : 1 ≤ 12*K)) le_rfl)
  have h₁ := mul_le_mul_of_nonneg_right (power_high hN h hu) hz
  have h₂ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ N^(4*η))
  have h₃ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 12*K*B*N*N^(4*η))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity : 0 ≤ N^(4*η)))
  apply le_of_mul_le_mul_left _ (show 0 < N^2 by positivity)
  linarith only [h₁,h₂,h₃]


end

end Steps.Sampling
