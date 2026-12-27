import Steps.AbelWindow

/-! Closure of the weighted absolute first moment under fixed integer rescaling. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

variable {τ : Line}

section Norms

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
  {f : ℕ → V} {g : ℕ → W}

lemma Beyond.bound (hg : Beyond τ g) (he : ∀ᶠ n in atTop, ‖f n‖ ≤ ‖g n‖) : Beyond τ f := by
  intro σ hσ
  refine Summable.of_norm_bounded_eventually (hg σ hσ) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [he] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (wt_nn σ n))]
  exact mul_le_mul_of_nonneg_right hn (wt_nn _ _)

lemma Beyond.major {u : ℕ → ℝ} (h : Beyond τ u) (he : ∀ᶠ n in atTop, ‖f n‖ ≤ u n) :
    Beyond τ f :=
  h.bound (he.mono fun _ hn => hn.trans (le_abs_self _))

lemma Beyond.add {v : ℕ → V} (hf : Beyond τ f) (hv : Beyond τ v) :
    Beyond τ (fun n => f n + v n) := by
  intro σ hσ
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (wt_nn σ n))
    _ ((hf _ hσ).add (hv _ hσ))
  intro n
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (wt_nn _ _)

lemma Beyond.norm (hf : Beyond τ f) : Beyond τ (fun n => ‖f n‖) :=
  hf.bound (Eventually.of_forall fun _ => by simp)

lemma Beyond.fin {ι : Type*} {s : Finset ι} {a : ι → ℕ → V} (ha : ∀ i ∈ s, Beyond τ (a i)) :
    Beyond τ (fun n => ∑ i ∈ s, a i n) := by
  intro σ hσ
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (wt_nn σ n))
    _ (summable_sum (fun i hi => ha i hi σ hσ))
  intro n
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (wt_nn _ _)

lemma replicate {B : ℕ} (hB : 0 < B) {a : ℕ → ℝ} (ha : Summable a)
    (hna : ∀ n, 0 ≤ a n) : Summable fun n => a (n/B) := by
  let F := fun p : ℕ × Fin B => a p.1
  have hF : Summable F := by
    rw [summable_prod_of_nonneg (show 0 ≤ F from fun _ => hna _)]
    refine ⟨fun _ => hasSum_fintype _ |>.summable, ?_⟩
    simpa [F,tsum_fintype] using ha.mul_left (B : ℝ)
  let j : ℕ → ℕ × Fin B := fun n => (n/B,⟨n%B,Nat.mod_lt n hB⟩)
  have hj : Function.Injective j := by
    intro x y h
    have d : x/B = y/B := congrArg Prod.fst h
    have m : x%B = y%B := congrArg (fun p : ℕ × Fin B => p.2.val) h
    calc
      x = B * (x/B) + x%B := (Nat.div_add_mod x B).symm
      _ = y := by rw [d,m,Nat.div_add_mod]
  exact hF.comp_injective hj

lemma Beyond.down (hf : Beyond τ f) {B : ℕ} (hB : 0 < B) :
    Beyond τ (fun n => f (n/B)) := by
  intro σ hσ
  have hr := replicate hB (hf σ hσ) (fun n => mul_nonneg (norm_nonneg _) (wt_nn σ n))
  apply Summable.of_norm_bounded_eventually hr
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop B] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (wt_nn σ n))]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.div_pos hn hB)
    (by exact_mod_cast Nat.div_le_self n B) (by linarith [τ.property.1])

end Norms

lemma Beyond.scale {f : ℕ → ℝ} (hf : Beyond τ f) (c : ℝ) : Beyond τ (fun n => c*f n) := by
  intro σ hσ
  simpa only [norm_mul,mul_assoc] using (hf σ hσ).mul_left ‖c‖

lemma beyond_const (τ : Line) (c : ℝ) : Beyond τ (fun _ => c) := by
  intro σ hσ
  exact (Real.summable_nat_rpow.mpr (by linarith [τ.property.1] : -σ-1 < -1)).mul_left ‖c‖

lemma moment_const (c : ℝ) : Moment (fun _ => c) := beyond_const mid c

lemma moment_sqrt : Moment (fun n => Real.sqrt (n : ℝ)) := by
  intro σ hσ
  change 1/2 < σ at hσ
  refine (Real.summable_nat_rpow.mpr (show 1/2 + (-σ-1) < -1 by linarith)).congr_atTop ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,wt,Real.rpow_add (by positivity)]

end

end Steps.Inverse
