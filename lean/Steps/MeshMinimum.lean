import Steps.MeshReps

/-! The minimizing residue, and even the order schedule, may change at the other endpoint. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


open Steps.Slope

variable {κ κ' : ℕ → ℕ → ℕ} {b n m : ℕ} {S : Set ℕ} {γ : ℝ} {s : ℕ → ℕ} {τ : Line}

lemma Chooses.upper (hx : Chooses κ b n) (hy : Chooses κ' b m) :
    difference κ b n - difference κ' b m ≤ motionSum b n m := by
  obtain ⟨r,hr,he⟩ := hy.2
  rw [he,motionSum]
  refine (sub_le_sub (hx.1 _ hr) le_rfl).trans ?_
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact single_le_sum (f:=fun j => ‖repError b j n - repError b j m‖)
    (fun _ _ => norm_nonneg _) hr

lemma Chooses.variation (hx : Chooses κ b n) (hy : Chooses κ' b m) :
    ‖difference κ b n - difference κ' b m‖ ≤ motionSum b n m := by
  rw [Real.norm_eq_abs,abs_le]
  refine ⟨?_,hx.upper hy⟩
  rw [neg_le,neg_sub]
  have he : motionSum b n m = motionSum b m n :=
    sum_congr rfl fun _ _ => norm_sub_rev _ _
  rw [he]
  exact hy.upper hx

theorem minimum_motion (hk : OrderOK κ) (hk' : OrderOK κ') (h0 : 0 < b) (hb : b ∈ S)
    (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1) (ht : edge S - γ/16 ≤ τ.val) :
    Beyond τ (fun i => difference κ b i - difference κ' b (s i)) := by
  apply (total_motion hb h hp hu ht).major
  filter_upwards [chooses hk h0,(h.limit hp).eventually (chooses hk' h0)] with n hn hm
  exact hn.variation hm

lemma loss_motion (κ κ' : ℕ → ℕ → ℕ) (b n m : ℕ) :
    loss κ b n ≤ loss κ' b m + ‖difference κ b n - difference κ' b m‖ := by
  have hp : 0 ≤ loss κ' b m := le_max_left _ _
  have hm : -difference κ' b m ≤ loss κ' b m := le_max_right _ _
  rw [Real.norm_eq_abs]
  exact max_le (add_nonneg hp (abs_nonneg _)) (by
    linarith [neg_le_abs (difference κ b n - difference κ' b m)])


end

end Steps.Sampling
