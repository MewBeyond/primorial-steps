import Steps.MeshMeasure

/-! Transfer a convergent sample moment to the original sequence with a controlled loss. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling


open Steps.Contour

variable {S : Set ℕ} {γ : ℝ} {s : ℕ → ℕ} {κ : ℕ → ℕ → ℕ} {b : ℕ}
  {E : ℕ → ℝ} {T : Set ℝ} {τ : Line}

lemma Observes.lower (ho : Observes κ b s E) (hk : OrderOK κ) (h0 : 0 < b) (hb : b ∈ S)
    (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1) (ht : edge S - γ/16 ≤ τ.val)
    (he : Beyond τ E) : Beyond τ (loss κ b) := by
  have hm := minimum_motion hk hk h0 hb h hp hu ht
  apply (he.norm.add hm.norm).major
  filter_upwards [ho] with i hi
  rw [Real.norm_of_nonneg (show 0 ≤ loss κ b i from le_max_left _ _),Real.norm_eq_abs (E i)]
  exact (loss_motion κ κ b i (s i)).trans (add_le_add hi.1 le_rfl)

lemma Observes.project (ho : Observes κ b s E) (hk : OrderOK κ) (h0 : 0 < b) (hb : b ∈ S)
    (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1) (hg : Gauge E T)
    {t y : ℝ} (ht : t ∈ T) (hyt : t < y) (hy : edge S - γ/16 < y)
    (he : y < edge S) :
    y ∈ powerSet (fun _ => 1) (loss κ b) := by
  obtain ⟨hl,hg'⟩ := hg.1 t ht
  have hy' := max_lt hyt hy
  let τ : Line := ⟨max t (edge S - γ/16),hl.trans (le_max_left _ _),
    hy'.trans (he.trans_le (edge_upper S))⟩
  have hm := ho.lower hk h0 hb h hp hu (τ:=τ) (le_max_right _ _) (fun _ hσ => hg' _ ((show t ≤ τ.val from le_max_left _ _).trans_lt hσ))
  rw [loss_power_one _ _ _ (hl.trans_lt hyt)]
  have hv (m : ℕ) : ‖loss κ b m‖ = loss κ b m := Real.norm_of_nonneg (le_max_left _ _)
  simpa only [hv] using hm _ hy'

lemma above_edge {t : ℝ} (hk : OrderOK κ) (h0 : 0 < b) (hb : b ∈ S) (ht : edge S < t) :
    ∀ᶠ m : ℕ in atTop, |difference κ b m| ≤ (m:ℝ)^t := by
  rcases lt_or_ge (edge S) 1 with h1|h1
  · haveI : NeZero b := ⟨h0.ne'⟩
    let τ : Line := ⟨edge S,edge_lower S,h1⟩
    exact subpower_difference hk h0 (right_prime_estimate (free_of_edge hb (τ:=τ) le_rfl)) ht
  exact power_difference hk h0 (h1.trans_lt ht)


end

end Steps.Inverse
