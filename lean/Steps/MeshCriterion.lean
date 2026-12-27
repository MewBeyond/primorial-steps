import Steps.MeshBlocks

/-! Factorial moduli and arbitrarily high perfect powers as lengths. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling


variable {bs : ℕ → ℕ} {S : Set ℕ} {r : ℕ} {a : ℕ → ℕ → ℕ}
  {σ : ℕ → ℝ} {κ : ℕ → ℕ → ℕ → ℕ}

theorem block_moments (ha : Exhausts bs S) (hr : 0 < r) (hc : ∀ n, Picks r (a n))
    (hk : ∀ n, OrderOK (κ n)) (hσ : Tendsto σ atTop (𝓝 (1/2))) (hu : ∀ n, 1/2 < σ n) :
    (∃ᶠ n in atTop, Summable fun j => loss (κ n) (bs n) (a n j) * wt (r*σ n) j) ↔
      edge S = 1/2 := by
  have hs (n) := sampled_blocks hr (hc n) (hk n) (observe_loss (κ n) (bs n) (a n))
    (power_gauge _ (p:=fun _ => 1) (Eventually.of_forall fun _ => le_rfl))
  have he := (sample_diagonal ha (inv_range hr).1 (inv_range hr).2
    (Eventually.of_forall hs) hσ (Eventually.of_forall hu)).1
  simp_rw [fun n => one_sample hr (bs n) (κ n) (a n) (hu n)] at he
  exact he.trans ⟨fun h => le_antisymm h (edge_lower S),fun h => h.le⟩

theorem factorial_blocks (hr : 0 < r) (hc : ∀ n, Picks r (a n)) (hk : ∀ n, OrderOK (κ n))
    (hσ : Tendsto σ atTop (𝓝 (1/2))) (hu : ∀ n, 1/2 < σ n) :
    (∃ᶠ n in atTop, Summable fun j => loss (κ n) n.factorial (a n j) * wt (r*σ n) j) ↔
      PrimitiveGRH :=
  (block_moments factorial_adequate.exhausts hr hc hk hσ hu).trans global_edge

theorem factorial_powers {k : ℕ → ℕ → ℕ} (hk : OrderOK k) (hr : 0 < r)
    (hσ : Tendsto σ atTop (𝓝 (1/2))) (hu : ∀ n, 1/2 < σ n) :
    (∃ᶠ n in atTop, Summable fun j => loss k n.factorial (j^r) * wt (r*σ n) j) ↔
      PrimitiveGRH :=
  factorial_blocks (a:=fun _ j => j^r) (κ:=fun _ => k) hr (fun _ => direct_pick hr)
    (fun _ => hk) hσ hu


end

end Steps.Inverse
