import Steps.LineChains

/-! One exponent per modulus, with every length and order allowed to vary. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
variable {κ : ℕ → ℕ → ℕ} {σ : ℕ → ℝ}

lemma loss_power_one (κ : ℕ → ℕ → ℕ) (b : ℕ) (s : ℝ) (hs : 1/2 < s) :
    s ∈ powerSet (fun _ => 1) (loss κ b) ↔
      Summable fun m : ℕ => loss κ b m * wt s m := by
  have he : (fun n : ℕ => scaled (loss κ b) s n ^ (1:ℝ) / (n:ℝ)) =ᶠ[atTop]
      (fun n => loss κ b n * wt s n) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Real.rpow_one,← Real.norm_of_nonneg (show 0 ≤ loss κ b n from le_max_left _ _)]
    rw [weight_split (loss κ b) s s hn,sub_self,zero_sub,Real.rpow_neg_one,div_eq_mul_inv]
  exact ⟨fun h => h.2.congr_atTop he,fun h => ⟨hs.le,h.congr_atTop he.symm⟩⟩

theorem diagonal_moments {bs : ℕ → ℕ} {S : Set ℕ} (hk : OrderOK κ) (ha : Exhausts bs S)
    (hσ : Tendsto σ atTop (𝓝 (1/2))) (hu : ∀ n, 1/2 < σ n) :
    (∃ᶠ n in atTop, Summable fun m => loss κ (bs n) m * wt (σ n) m) ↔ edge S = 1/2 := by
  have he := (diagonal (κ:=fun _ => κ)
    (T:=fun n => powerSet (fun _ => 1) (loss κ (bs n))) ha
    (Eventually.of_forall fun _ =>
      ⟨hk,powers_fit (between_loss _ _) (Eventually.of_forall fun _ => le_rfl)⟩)
    hσ (Eventually.of_forall hu)).1
  simp_rw [fun n => loss_power_one κ (bs n) (σ n) (hu n)] at he
  exact he.trans ⟨fun h => le_antisymm h (edge_lower S),fun h => h.le⟩

theorem factorial_diagonal (hk : OrderOK κ)
    (hσ : Tendsto σ atTop (𝓝 (1/2))) (hu : ∀ n, 1/2 < σ n) :
    (∃ᶠ n in atTop, Summable fun m => loss κ n.factorial m * wt (σ n) m) ↔ PrimitiveGRH :=
  (diagonal_moments hk factorial_adequate.exhausts hσ hu).trans global_edge

theorem factorial_power_limit {p : ℕ → ℕ → ℝ}
    (hk : OrderOK κ) (hp : ∀ n m, 1 ≤ p n m) :
    Tendsto (fun n => sInf (powerSet (p n) (loss κ n.factorial))) atTop
      (𝓝 (edge Set.univ)) :=
  critical_limit (κ:=fun _ => κ) factorial_adequate.exhausts
    (Eventually.of_forall fun n =>
      ⟨hk,powers_fit (between_loss _ _) (Eventually.of_forall (hp n))⟩)

theorem factorial_point_limit (hk : OrderOK κ) :
    Tendsto (fun n : ℕ => sInf (pointSet (difference κ n.factorial))) atTop
      (𝓝 (edge Set.univ)) :=
  critical_limit (κ:=fun _ => κ) factorial_adequate.exhausts
    (Eventually.of_forall fun _ => ⟨hk,points_fit (between_difference _ _)⟩)

end

end Steps.Inverse
