import Steps.MeshGroup

/-! A dyadic absolute bound gives all strictly higher weighted moments. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


lemma dyadic_power {x : ℝ} (hx : x < 0) :
    Summable (fun k : ℕ => ((↑((2:ℕ)^k)):ℝ)^x) := by
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ (2:ℝ)^x)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hx)
  refine hg.congr fun k => ?_
  push_cast
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (k:ℝ),Real.rpow_mul_natCast (by norm_num)]

variable {V : Type} [NormedAddCommGroup V] {f : ℕ → V} {τ : Line} {α σ C : ℝ}

lemma dyadic_compare (hs : 0 < σ) {N : ℕ} (hN : 0 < N)
    (h : (∑ i ∈ blocks N, ‖f i‖) ≤ C*(N:ℝ)^(1+α)) :
    (∑ i ∈ blocks N, ‖f i‖ * wt σ i) ≤ C*(N:ℝ)^(α-σ) := by
  have hp : 0 < (N:ℝ) := by positivity
  have hw (i) (hi : i ∈ blocks N) : wt σ i ≤ wt σ N :=
    Real.rpow_le_rpow_of_nonpos hp (Nat.cast_le.mpr (mem_Ico.mp hi).1) (by linarith)
  refine (sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (hw i hi) (norm_nonneg (f i)))).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right h (wt_nn _ _)).trans_eq ?_
  rw [wt,mul_assoc,← Real.rpow_add hp,show 1+α+(-σ-1)=α-σ by ring]

lemma dyadic_at (hs : 0 < σ) (ha : α < σ)
    (h : ∀ᶠ N : ℕ in atTop, (∑ i ∈ blocks N, ‖f i‖) ≤ C*(N:ℝ)^(1+α)) :
    Summable (fun i => ‖f i‖ * wt σ i) := by
  apply (dyadic_summable (f:=fun i => ‖f i‖ * wt σ i)
    (fun _ => mul_nonneg (norm_nonneg _) (wt_nn _ _))).mp
  have ht : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine Summable.of_norm_bounded_eventually
    ((dyadic_power (show α-σ < 0 by linarith)).mul_left C) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht.eventually h] with n hn
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (wt_nn _ _))]
  exact dyadic_compare hs (by positivity) hn

lemma dyadic_moment (ha : α ≤ τ.val)
    (h : ∀ᶠ N : ℕ in atTop, (∑ i ∈ blocks N, ‖f i‖) ≤ C*(N:ℝ)^(1+α)) :
    Beyond τ f := by
  intro σ hσ
  exact dyadic_at (by linarith [τ.property.1]) (ha.trans_lt hσ) h


end

end Steps.Sampling
