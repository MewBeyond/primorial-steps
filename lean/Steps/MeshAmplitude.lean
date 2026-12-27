import Steps.MeshLogs

/-! Stability of the amplitude in a dyadic interval. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section

variable {η σ N K x y z e : ℝ}

lemma Inside.upper (hx : Inside N K x) (hN : 0 < N) (hs : 0 ≤ σ) :
    x^σ ≤ (K*N)^σ := Real.rpow_le_rpow (hx.pos hN).le hx.2 hs

lemma amplitude_upper (hs : 0 < σ) (hu : σ ≤ 2) (hN : 0 < N) (hp : 0 ≤ e)
    (he : e ≤ 1) (hx : Inside N K x) (hy : Inside N K y) (h : |x-y| ≤ N*e^2) :
    x^σ - y^σ ≤ 8*e * (K*N)^σ := by
  have hb : x ≤ (1+2*e)*y := by
    have h₁ : e^2 ≤ e := by nlinarith
    linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_left h₁ hN.le,
      mul_le_mul_of_nonneg_left hy.1 hp]
  have hh := Real.rpow_le_rpow (hx.pos hN).le hb hs.le
  have hy' := hy.pos hN
  rw [Real.mul_rpow (by positivity) hy'.le] at hh
  have hpow : (1+2*e)^σ ≤ 1+8*e := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+2*e) hu).trans ?_
    rw [Real.rpow_two]
    nlinarith
  have hl := hh.trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hy'.le σ))
  linarith only [hl,mul_le_mul_of_nonneg_left (hy.upper hN hs.le) hp]

lemma amplitude (hs : 0 < σ) (hu : σ ≤ 2) (hN : 0 < N) (hp : 0 ≤ e)
    (he : e ≤ 1) (hx : Inside N K x) (hy : Inside N K y) (h : |x-y| ≤ N*e^2) :
    |x^σ-y^σ| ≤ 8*e * (K*N)^σ := by
  refine abs_le.mpr ⟨?_,amplitude_upper hs hu hN hp he hx hy h⟩
  rw [neg_le,neg_sub]
  exact amplitude_upper hs hu hN hp he hy hx (by rwa [abs_sub_comm])

lemma gram_bound (hη : 0 < η) (hs : 0 < σ) (hN : 0 < N)
    (hx : Inside N K x) (hz : Inside N K z) :
    ‖gram η σ x z‖ ≤ ((K*N)^σ)^2*volumeW η := by
  have hp := hx.pos hN
  have hp' := hz.pos hN
  have hKN := hp.trans_le hx.2
  rw [gram,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),sq]
  exact mul_le_mul (mul_le_mul (hx.upper hN hs.le) (hz.upper hN hs.le) (by positivity)
    (Real.rpow_nonneg (hp.le.trans hx.2) _)) (spectral_bound hη _) (norm_nonneg _)
      (by positivity)

lemma gram_near (hη : 0 < η) (hs : 0 < σ) (hN : 0 < N)
    (hx : Inside N K x) (hy : Inside N K y) (hz : Inside N K z) :
    ‖gram η σ x z-gram η σ y z‖ ≤ 2*((K*N)^σ)^2*volumeW η :=
  (norm_sub_le _ _).trans ((add_le_add (gram_bound hη hs hN hx hz)
    (gram_bound hη hs hN hy hz)).trans_eq (by ring))

end

end Steps.Sampling
