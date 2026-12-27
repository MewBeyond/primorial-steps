import Steps.MeshSparse

/-! A local or global zero boundary from one measurement per power interval. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling


variable {bs : ℕ → ℕ} {S : Set ℕ} {r : ℕ} {a : ℕ → ℕ → ℕ}
  {p E : ℕ → ℕ → ℝ} {κ : ℕ → ℕ → ℕ → ℕ}

theorem block_power_limit (ha : Exhausts bs S) (hr : 0 < r) (hc : ∀ n, Picks r (a n))
    (hk : ∀ n, OrderOK (κ n)) (ho : ∀ n, Observes (κ n) (bs n) (a n) (E n))
    (hp : ∀ n, ∀ᶠ j in atTop, 1 ≤ p n j) :
    Tendsto (fun n => sInf (rescaled r (powerSet (p n) (E n)))) atTop (𝓝 (edge S)) :=
  sample_limit ha (inv_range hr).1 (inv_range hr).2 (Eventually.of_forall fun n =>
    sampled_blocks hr (hc n) (hk n) (ho n) (power_gauge _ (hp n)))

theorem block_point_limit (ha : Exhausts bs S) (hr : 0 < r) (hc : ∀ n, Picks r (a n))
    (hk : ∀ n, OrderOK (κ n)) (ho : ∀ n, Observes (κ n) (bs n) (a n) (E n)) :
    Tendsto (fun n => sInf (rescaled r (pointSet (E n)))) atTop (𝓝 (edge S)) :=
  sample_limit ha (inv_range hr).1 (inv_range hr).2 (Eventually.of_forall fun n =>
    sampled_blocks hr (hc n) (hk n) (ho n) (point_gauge _))

lemma one_sample (hr : 0 < r) (b : ℕ) (κ : ℕ → ℕ → ℕ) (a : ℕ → ℕ) {σ : ℝ} (hs : 1/2 < σ) :
    σ ∈ rescaled r (powerSet (fun _ => 1) (fun j => loss κ b (a j))) ↔
      Summable fun j => loss κ b (a j) * wt (r*σ) j := by
  have he : (fun j : ℕ => scaled (fun m => loss κ b (a m)) (r*σ) j ^ (1:ℝ) / (j:ℝ))
      =ᶠ[atTop] (fun j => loss κ b (a j) * wt (r*σ) j) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    rw [Real.rpow_one,← Real.norm_of_nonneg
      (show 0 ≤ loss κ b (a j) from le_max_left _ _)]
    rw [weight_split (fun m => loss κ b (a m)) (r*σ) (r*σ) hj,
      sub_self,zero_sub,Real.rpow_neg_one,div_eq_mul_inv]
  have hl : 1/2 ≤ (r:ℝ)*σ :=
    hs.le.trans (le_mul_of_one_le_left (by linarith) (by exact_mod_cast hr))
  exact ⟨fun h => h.2.2.congr_atTop he,fun h => ⟨hs.le,hl,h.congr_atTop he.symm⟩⟩


end

end Steps.Inverse
