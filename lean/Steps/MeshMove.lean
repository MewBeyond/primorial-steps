import Steps.MeshSaving

/-! A length map may repeat observations and need not be monotone. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


def Moves (γ : ℝ) (s : ℕ → ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, |(s m:ℝ)-m| ≤ C*(m:ℝ)^(1-γ)

variable {γ : ℝ} {s : ℕ → ℕ}

lemma Moves.close (h : Moves γ s) (hp : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)/2 ≤ s m ∧ (s m:ℝ) ≤ 2*m := by
  obtain ⟨C,_,hc⟩ := h
  filter_upwards [hc,absorb (2*C) (show 1-γ < 1 by linarith)] with m hm hh
  rw [Real.rpow_one] at hh
  obtain ⟨hl,hu⟩ := abs_le.mp hm
  exact ⟨by linarith,by linarith⟩

lemma Moves.limit (h : Moves γ s) (hp : 0 < γ) : Tendsto s atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [h.close hp,eventually_ge_atTop (2*n)] with m hm hh
  have hv : 2*(n:ℝ) ≤ m := by exact_mod_cast hh
  have hl : (n:ℝ) ≤ s m := by linarith [hm.1]
  exact_mod_cast hl

lemma Moves.grid_bound (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1)
    {B : ℝ} (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ blocks N,
      B*|(s i:ℝ)-i| + 1 ≤ (N:ℝ)*((tiny (γ/8) N)^2)^2 := by
  obtain ⟨C,hC,hc⟩ := h
  have ht := absorb (B*C*(2:ℝ)^(1-γ)+1) (show 1-γ < 1-γ/2 by linarith)
  obtain ⟨n,hn⟩ := eventually_atTop.mp hc
  filter_upwards [ht,eventually_ge_atTop n,eventually_gt_atTop (0:ℕ)] with N hh hN hN' i hi
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  have hp' : 0 < (N:ℝ) := by positivity
  have hv := (hn i (hN.trans hl)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (show (i:ℝ) ≤ 2*N by exact_mod_cast hr.le) (by linarith)) hC)
  have hw := Real.one_le_rpow (show 1 ≤ (N:ℝ) by exact_mod_cast hN') (show 0 ≤ 1-γ by linarith)
  rw [Real.mul_rpow (by norm_num) hp'.le] at hv
  refine le_trans ?_ (hh.trans_eq ?_)
  · linarith only [hw,mul_le_mul_of_nonneg_left hv hb.le]
  · rw [tiny,← pow_mul,← Real.rpow_mul_natCast hp'.le,
      show 1-γ/2=1+(-(γ/8))*↑((2:ℕ)*2) by push_cast; ring,Real.rpow_add hp',Real.rpow_one]


end

end Steps.Sampling
