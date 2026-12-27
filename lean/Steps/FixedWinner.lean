import Steps.TwoClass
import Steps.FirstChoice

/-! In a single winning modulus the same residue works for every order. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

lemma change_order {b m k l : ℕ} {z : ℕ × ℕ}
    (hl : 0 < l) (h : First {b} z m k) : First {b} z m l := by
  have hb : 0 < z.1 := entry_pos h.1
  have he := mem_singleton.mp (entered.mp h.1).1
  refine ⟨h.1,?_⟩
  intro i hi hn
  have h₁ : i.1 = z.1 := (mem_singleton.mp (entered.mp hi).1).trans he.symm
  have ht := h.2 i hi hn
  unfold stepAt at ht ⊢
  rw [h₁] at ht ⊢
  apply Nat.mul_lt_mul_of_pos_right _ hb
  apply Nat.pow_lt_pow_left _ hl.ne'
  by_contra! hn'
  exact ht.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn' _))

theorem common_winner {A : Set ℕ} {v b : ℕ} {ρ ε : ℝ}
    (H : Classification A v ρ ε) (law : LawFor A v) (he : leaders A v ρ = {b}) :
    ∀ᶠ m : ℕ in atTop, ∃! r : ℕ, r ∈ units b ∧ ∀ k ≥ 2, First {b} (b,r) m k ∧
      ∀ wide : Bool, (wide = true → Input) → Wins A (b,r) m k wide := by
  filter_upwards [unique_winner H law,classified_wins H] with m hu hw
  rw [he] at hu hw
  obtain ⟨⟨d,r⟩,hz,hh⟩ := hu 2 le_rfl
  have hd : d = b := mem_singleton.mp (entered.mp hz.1.1).1
  subst d
  refine ⟨r,⟨(entered.mp hz.1.1).2,?_⟩,?_⟩
  · intro k hk
    have hp := change_order (by omega : 0 < k) hz.1
    exact ⟨hp,hw k hk _ hp⟩
  intro s hs
  exact congrArg Prod.snd (hh (b,s) (hs.2 2 le_rfl))

theorem two_winners {A : Set ℕ} {v b r u : ℕ} {ρ ε M : ℝ}
    (H : Classification A v ρ ε) (he : leaders A v ρ = {b})
    (h : PairOfUnits b r u) (hr : PrimeRace b r u) (hM : 0 ≤ M) (N : ℕ) :
    ∃ m ≥ N, StepMargin {b} (b,u) true M m ∧
      ∀ k ≥ 2, ∀ wide : Bool, (wide = true → Input) → Wins A (b,u) m k wide := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (classified_wins H)
  rw [he] at hL
  obtain ⟨m,hm,hh,_⟩ := two_lead h hr M (N+L)
  have hz : (b,u) ∈ entries {b} := entered.mpr ⟨mem_singleton_self _,h.symm.mem⟩
  exact ⟨m,by omega,hh,fun k hk => hL m (by omega) k hk _ ⟨hz,cheaper hz hM hh hk⟩⟩

theorem threshold_winner {t b : ℕ} (ht : 2 ≤ t) (h : Winner t b)
    (law : ∀ d : ℕ, t ≤ d → Law d) :
    ∀ᶠ m : ℕ in atTop, ∃! r : ℕ, r ∈ units b ∧ ∀ k ≥ 2, First {b} (b,r) m k ∧
      ∀ wide : Bool, (wide = true → Input) → Wins (above t) (b,r) m k wide := by
  obtain ⟨v,ρ,ε,_,H,he,_⟩ := selected ht h law
  exact common_winner H (fun d hd => law _ (candidate.mp hd).2.2) he

theorem threshold_race {t b r : ℕ} {M : ℝ} (ht : 2 ≤ t) (h : Winner t b)
    (law : ∀ d : ℕ, t ≤ d → Law d) (hs : Signals {b})
    (hr : r ∈ units b) (hM : 0 ≤ M) :
    Thick fun m => StepMargin {b} (b,r) true M m ∧
      ∀ k ≥ 2, ∀ wide : Bool, (wide = true → Input) → Wins (above t) (b,r) m k wide := by
  obtain ⟨v,ρ,ε,_,H,he,_⟩ := selected ht h law
  have hz : (b,r) ∈ entries (leaders (above t) v ρ) := by
    rw [he];exact entered.mpr ⟨mem_singleton_self _,hr⟩
  have hh := all_winners H (by rw [he];exact hs) hz hM
  rwa [he] at hh

end Steps.Slope.Race
