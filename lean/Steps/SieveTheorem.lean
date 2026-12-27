import Steps.SieveTurn

/-! Squarefree values in arbitrary primitive progressions, with a uniform relative power saving. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b H : ℕ} {γ δ : ℝ}

set_option exponentiation.threshold 60000

def Distribution (γ : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      (top m a b:ℝ) ≤ (m:ℝ)^γ → error m a b ≤ C*(m:ℝ)^(1-δ)

theorem distribution (hg : γ < 913/234) : Distribution γ := by
  obtain ⟨L,hL,hk⟩ := scale_for hg
  have hδ : gain L ≤ 1 := by
    unfold gain
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) L]
  refine ⟨gain L,gain_pos _,hδ,(Box.cost L:ℝ)+3,by positivity,?_⟩
  filter_upwards [enough hL] with m he
  have hr := he.1
  intro a b ha hb hc hh
  have ht := admissible_height hr hg hk hh
  have h := from_roots hr.pos he.square ha hc hr.2.2.2 (broad_top hr.length hr.pos ht)
    (he.roots hb hc ht)
  have hm : (0:ℝ) < m := by exact_mod_cast hr.length
  rw [Real.rpow_sub hm,Real.rpow_one,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left (root_gain hr) (abs_nonneg _)).trans h

theorem long_progressions {β : ℝ} (hβ : 234/913 < β) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      (top m a b:ℝ)^β ≤ m → error m a b ≤ C*(m:ℝ)^(1-δ) := by
  have hβ' : 0 < β := by linarith
  have hg : β⁻¹ < 913/234 := by rw [← one_div,div_lt_iff₀ hβ'];linarith
  obtain ⟨δ,hδ,hd,C,hC,he⟩ := distribution hg
  refine ⟨δ,hδ,hd,C,hC,?_⟩
  filter_upwards [he] with m hm
  intro a b ha hb hc hh
  exact hm a b ha hb hc ((Real.le_rpow_inv_iff_of_pos (by positivity)
    (by positivity) hβ').mpr hh)


end

end Steps.Sieve
