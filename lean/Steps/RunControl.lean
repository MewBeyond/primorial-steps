import Steps.RunDensity

/-! Root-scale estimates outside sets negligible for every recurring event. -/

namespace Steps.Slope.Race

open Filter Topology Finset Steps.Inverse
open scoped Classical BigOperators

noncomputable section

def RootControl (f : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ Preserves (fun n => ‖f n‖ ≤ C*Real.sqrt n)

lemma root_weight {m : ℕ} (hm : 0 < m) :
    Real.sqrt m * wt (1/2) m * m = 1 := by
  have hp : 0 < (m:ℝ) := by positivity
  rw [Real.sqrt_eq_rpow,wt,← Real.rpow_add hp,show (1:ℝ)/2+(-(1/2)-1) = -1 by ring,
    Real.rpow_neg_one,inv_mul_cancel₀ hp.ne']

variable {f g : ℕ → ℝ}

lemma control_half (h : Summable (fun m => ‖f m‖ * wt (1/2) m)) :
    RootControl f := by
  refine ⟨1,by norm_num,(remove_large h (fun _ => mul_nonneg (norm_nonneg _) (wt_nn _ _))).weaken ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm h'
  rw [one_mul]
  have hw : 0 < wt (1/2) m := by unfold wt; positivity
  apply le_of_mul_le_mul_right _ (show 0 < wt (1/2) m * m by positivity)
  rw [← mul_assoc,← mul_assoc,root_weight hm,mul_comm _ (m:ℝ)]
  exact h'

lemma natural_control {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, ‖f n‖ ≤ C*Real.sqrt n) : RootControl f :=
  ⟨C,hc,preserved h⟩

lemma RootControl.bound (hg : RootControl g) (h : ∀ᶠ n in atTop, ‖f n‖ ≤ ‖g n‖) :
    RootControl f := by
  obtain ⟨C,hc,hg⟩ := hg
  refine ⟨C,hc,hg.weaken ?_⟩
  filter_upwards [h] with m hm h'
  exact hm.trans h'

lemma RootControl.add (hf : RootControl f) (hg : RootControl g) :
    RootControl (fun m => f m + g m) := by
  obtain ⟨D,hd,hf⟩ := hf
  obtain ⟨C,hc,hg⟩ := hg
  refine ⟨D+C,add_nonneg hd hc,(hf.and hg).weaken (Eventually.of_forall fun n h => ?_)⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add h.1 h.2)

lemma RootControl.scale (hf : RootControl f) (c : ℝ) :
    RootControl (fun m => c * f m) := by
  obtain ⟨C,hc,hf⟩ := hf
  refine ⟨‖c‖*C,by positivity,hf.weaken (Eventually.of_forall fun m h => ?_)⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma RootControl.sub (hf : RootControl f) (hg : RootControl g) :
    RootControl (fun m => f m - g m) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma RootControl.fin {ι : Type} {s : Finset ι} {a : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, RootControl (a i)) : RootControl (fun m => ∑ i ∈ s, a i m) := by
  choose! C hc using h
  refine ⟨∑ i ∈ s, C i,sum_nonneg fun i hi => (hc i hi).1,
    (preserve_all s (f:=fun i m => ‖a i m‖ ≤ C i*Real.sqrt m)
      (fun i hi => (hc i hi).2)).weaken (Eventually.of_forall fun m hm => ?_)⟩
  rw [sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum hm)


end

end Steps.Slope.Race
