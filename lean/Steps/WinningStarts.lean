import Steps.StepMargin

/-! Unique least entry and all the reduced starts realizing the minimum. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

def First (B : Finset ℕ) (z : ℕ × ℕ) (m k : ℕ) : Prop :=
  z ∈ entries B ∧ ∀ i ∈ entries B, i ≠ z → stepAt z m k < stepAt i m k

def Wins (A : Set ℕ) (z : ℕ × ℕ) (m k : ℕ) (wide : Bool) : Prop :=
  IsLeast (allowed A m k wide) (stepAt z m k) ∧
  ∀ a b g : ℕ, 0 < a → 0 < b → b ∈ A → a.Coprime b → 0 < g →
    g*b = stepAt z m k →
    (Progression k m (g*a) (g*b) ∧ Within wide m a b ↔
      b = z.1 ∧ a < m ∧ z.2 ≡ a [MOD b] ∧ cost m a b = cost m z.2 z.1 ∧
      g = cost m z.2 z.1 ^ k)

lemma first_least {A : Set ℕ} {v m k : ℕ} {ρ : ℝ} {z : ℕ × ℕ}
    (h : First (leaders A v ρ) z m k) :
    IsLeast (↑(options A v ρ m k) : Set ℕ) (stepAt z m k) := by
  obtain ⟨hb,hr⟩ := entered.mp h.1
  refine ⟨options_iff.mpr ⟨_,hb,_,hr,rfl⟩,?_⟩
  intro d hd
  obtain ⟨b,hb,r,hr,rfl⟩ := options_iff.mp hd
  by_cases he : (b,r) = z
  · rw [← he]; exact le_rfl
  exact (h.2 (b,r) (entered.mpr ⟨hb,hr⟩) he).le

lemma first_wins {A : Set ℕ} {v m k : ℕ} {ρ ε : ℝ} {z : ℕ × ℕ} {wide : Bool}
    (hk : 2 ≤ k) (h : First (leaders A v ρ) z m k)
    (hband : Band A v ρ ε m k wide) (hw : Budget (ρ+ε) m k (stepAt z m k))
    (hmin : IsLeast (allowed A m k wide) (stepAt z m k)) : Wins A z m k wide := by
  refine ⟨hmin,?_⟩
  intro a b g ha hb hA hc hg he
  rw [hband a b g ha hb hA hc hg (he.symm ▸ hw : Budget _ _ _ (g*b))]
  constructor
  · rintro ⟨hu,hl,_,hd⟩
    obtain ⟨r,hr,_,hr',hd'⟩ := reduce_start (m := m) ha hb hc
    have hle := Nat.le_of_dvd hg (dvd_trans (pow_dvd_pow_of_dvd hd' k) hd)
    have hz : (b,r) = z := by
      by_contra hn
      exact (h.2 (b,r) (entered.mpr ⟨hu,hr⟩) hn).not_ge
        ((Nat.mul_le_mul_right b hle).trans he.le)
    subst z
    have he' : g = cost m r b ^ k := Nat.eq_of_mul_eq_mul_right hb he
    refine ⟨rfl,hl,hr',?_,he'⟩
    exact Nat.le_antisymm
      ((Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp ((Nat.le_of_dvd hg hd).trans he'.le))
      (Nat.le_of_dvd (cost_pos _ _ _) hd')
  rintro ⟨rfl,hl,_,hc',rfl⟩
  refine ⟨(entered.mp h.1).1,hl,?_,by rw [hc']⟩
  exact full_power (cost_pos _ _ _)

theorem classified_wins {A : Set ℕ} {v : ℕ} {ρ ε : ℝ}
    (H : Classification A v ρ ε) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≥ 2, ∀ z : ℕ × ℕ, First (leaders A v ρ) z m k →
      ∀ wide : Bool, (wide = true → Input) → Wins A z m k wide := by
  filter_upwards [H] with m hm k hk z h wide hw
  obtain ⟨hb,hc,d,ho,hd⟩ := hm k hk wide hw
  have he := first_least h
  apply first_wins hk h hb (hc _ he.1).1
  rwa [he.unique ho]

theorem all_winners {A : Set ℕ} {v : ℕ} {ρ ε M : ℝ} {z : ℕ × ℕ}
    (H : Classification A v ρ ε) (h : Signals (leaders A v ρ))
    (hz : z ∈ entries (leaders A v ρ)) (hM : 0 ≤ M) :
    Thick fun m => StepMargin (leaders A v ρ) z true M m ∧
      ∀ k ≥ 2, ∀ wide : Bool, (wide = true → Input) → Wins A z m k wide := by
  have he : Same (leaders A v ρ) ρ := fun _ hu => (leader_mem.mp hu).2
  apply (all_orders he h hz true hM).mono
  filter_upwards [classified_wins H] with m hm hp
  exact ⟨hp,fun k hk => hm k hk z ⟨hz,cheaper hz hM hp hk⟩⟩

end Steps.Slope.Race
