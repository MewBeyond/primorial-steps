import Steps.MeshEnvelope

/-! Combining the weighted square bound and the pointwise high-frequency bound. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


variable {σ η C K a : ℝ} {N : ℕ} {F : ℂ → ℂ} {g : ℝ → ℂ}

lemma envelope_int (hη : 0 < η) (hi : Integrable (fun t => density η t * ‖g t‖^2))
    (C N K A : ℝ) :
    Integrable (envelope C η N K A g) ∧
    (∫ t, envelope C η N K A g t) =
      C*N^(4*η)*(volumeW η*(12*K*A) + squareMass η g / A) := by
  have hh := (density_int hη).mul_const (12*K*A)
  unfold envelope
  refine ⟨(hh.add (hi.div_const A)).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hh (hi.div_const A),integral_mul_const,
    integral_div,volumeW,squareMass]

theorem Dominated.integral (hd : Dominated F σ η C) (hc : 0 ≤ C)
    (hN : 0 < N) (hK : 1 ≤ K) (hp : 0 < a) (ha : 1 ≤ (N:ℝ)*a)
    (hη : 0 < η) (hu : 2*η ≤ 1)
    (hi : Integrable (fun t => density η t * ‖g t‖^2))
    (hl : squareMass η g ≤ allowance N η σ K (a^2))
    (hm : ∀ t, height t * ‖g t‖ ≤ 12*K*budget N σ K*N) :
    ‖∫ t, multiplier F σ t * g t‖ ≤
      56*C*K*volumeW η*(N:ℝ)^(4*η)*budget N σ K*a := by
  let B := budget N σ K
  have hk := zero_lt_one.trans_le hK
  have hb : 0 < B := by unfold B budget; positivity
  obtain ⟨hj,he⟩ := envelope_int hη hi C N K (B*a)
  refine (norm_integral_le_of_norm_le hj (Eventually.of_forall
    (hd.enclose hc (N:=(N:ℝ)) (by positivity) hK hb hp ha hη hu hm))).trans ?_
  rw [he]
  have hl' : squareMass η g / (B*a) ≤ 44*K*volumeW η*(B*a) := by
    rw [div_le_iff₀ (by positivity)]
    exact hl.trans_eq (by unfold allowance B; ring)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl') (by positivity)).trans_eq ?_
  unfold B
  ring


end

end Steps.Sampling
