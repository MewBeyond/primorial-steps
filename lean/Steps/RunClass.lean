import Steps.RunControl
import Steps.MeshReps

/-! At the closed half exponent, the genuine prime-power variation has finite charge. -/

namespace Steps.Slope.Race

open Filter Topology Finset Steps.Inverse Steps.Contour Steps.Sampling
open scoped Classical BigOperators

noncomputable section

open DirichletCharacter

variable {S : Set ℕ} {b j r : ℕ} {γ : ℝ} {s : ℕ → ℕ}

lemma half_ap (hb : b ∈ S) (hj : j ∈ units b) (hr : r.Coprime b)
    (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1) (he : Steps.Inverse.edge S = 1/2) :
    RootControl (fun i => apError b r (dilate b j i) - apError b r (dilate b j (s i))) := by
  haveI : NeZero b := ⟨((mem_units.mp hj).1.trans_le (mem_units.mp hj).2.1).ne'⟩
  have hg := h.regular hp hu hj
  have hk : 1 ≤ 4*(b:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) b]
  have hh (χ : DirichletCharacter ℂ b) := window_transport hk (by positivity) (by linarith)
    hg hb χ (α:=1/2) (by norm_num) (by linarith)
  refine control_half (Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (wt_nn _ _)) ?_
      (summable_sum (s:=univ) (fun χ _ => hh χ)))
  intro n
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (ap_sum hr _ _) (wt_nn _ _)

lemma roots_compare {m n : ℕ} (h : (n:ℝ) ≤ 2*m) : Real.sqrt n ≤ 2*Real.sqrt m := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) m]

lemma half_gap (hj : j ∈ units b) (r : ℕ) {v : ℕ → ℕ}
    (hv : Tendsto v atTop atTop) (ht : ∀ᶠ m : ℕ in atTop, (v m:ℝ) ≤ 2*m) :
    RootControl (fun i => smallGap b r j (v i)) := by
  have hph := phi_pos ((mem_units.mp hj).1.trans_le (mem_units.mp hj).2.1)
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let C := phi b*(2*Real.log 4)*Real.sqrt (b:ℝ)
  have hc : 0 ≤ C := by unfold C; positivity
  refine natural_control (show 0 ≤ 2*C+1 by positivity) ?_
  filter_upwards [ht,hv.eventually (eventually_ge_atTop (8:ℕ)),eventually_ge_atTop (1:ℕ)]
    with n hn h₁ h₂
  have h₃ : 1 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num;exact_mod_cast h₂)
  rw [Real.norm_eq_abs]
  refine (gap_small hj r h₁).trans ?_
  change C * Real.sqrt (v n) + 1 ≤ _
  linarith only [mul_le_mul_of_nonneg_left (roots_compare hn) hc,h₃]


end

end Steps.Slope.Race
