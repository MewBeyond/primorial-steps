import Steps.MeshDual

/-! A dyadic mean estimate for arbitrary displaced evaluations of a summatory error. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


variable {N : ℕ} {σ K a η : ℝ} {x y : ℕ → ℕ} {F : ℂ → ℂ} {v : ℕ → ℂ} {μ : ℂ}

lemma scale_unit {X : ℝ} (hp : 0 < a) (hu : a ≤ 1) (hX : 0 ≤ X)
    (ht : 1 ≤ X*a^2) : 1 ≤ X*a :=
  ht.trans (mul_le_mul_of_nonneg_left (by nlinarith) hX)

theorem window_mean (hw : Window σ F v μ) (hl : 1/2 < σ) (hu : σ ≤ 2)
    (hη : 0 < η) (he : 2*η ≤ 1) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {a : ℝ} {x y : ℕ → ℕ},
      0 < N → 0 < a → a ≤ 1 → 1 ≤ (N:ℝ)*a^2 → Grid N K (a^2) x y →
      (∑ i ∈ blocks N, ‖remainderAt v μ (x i) - remainderAt v μ (y i)‖) ≤
        C * (N:ℝ)^(4*η) * budget N σ K * a := by
  have hu' : σ ≤ 3 := by linarith
  have hs : 0 < σ := by linarith
  obtain ⟨D,hD,hd⟩ := window_bound hw hl hu' hη
  have hm := volumeW_nn η
  have hk := zero_lt_one.trans_le hK
  refine ⟨‖unitFactor‖*56*D*K*volumeW η,by positivity,?_⟩
  intro N a x y hN hp ha ht h
  obtain ⟨c,hc,heq⟩ := h.dual_norm hN hw hl hu'
  obtain ⟨hi,hb⟩ := h.blend_bound hη hs hu hN hK (by positivity) (by nlinarith) ht hc
  have ht' := scale_unit hp ha (Nat.cast_nonneg _) ht
  rw [heq]
  refine (mul_le_mul_of_nonneg_left (hd.integral hD hN hK hp ht' hη he hi hb
    (h.high hN hs hc)) (norm_nonneg _)).trans_eq ?_
  ring


end

end Steps.Sampling
