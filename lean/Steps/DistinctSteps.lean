import Steps.TopPrime

/-! No ties between distinct entries, even if different powers are used. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

def Separated (B : Finset ℕ) (m : ℕ) : Prop :=
  ∀ i ∈ entries B, ∀ z ∈ entries B, ∀ k : ℕ, 0 < k → ∀ l : ℕ, 0 < l →
    stepAt i m k = stepAt z m l → i = z

theorem no_ties {B : Finset ℕ} (law : ∀ b ∈ B, Law b) :
    ∀ᶠ m : ℕ in atTop, Separated B m := by
  have he : ∀ᶠ m : ℕ in atTop, ∀ b ∈ B, b ≤ m ∧
      (2 ≤ b → ∀ r ∈ units b, ∃ p ∈ primes b r 1 (b*m), (b-1)*m < p) := by
    refine (eventually_all_finset _).mpr fun b hb => ?_
    by_cases h : 2 ≤ b
    · filter_upwards [eventually_ge_atTop b,top_prime h (law _ hb)] with m hm hu
      exact ⟨hm,fun _ => hu⟩
    filter_upwards [eventually_ge_atTop b] with m hm
    exact ⟨hm,fun ha => (h ha).elim⟩
  filter_upwards [he] with m hm
  have hl (i : ℕ × ℕ) (hi : i ∈ entries B) (z : ℕ × ℕ) (hz : z ∈ entries B)
      (k l : ℕ) (hk : 0 < k) (hu : z.1 ≤ i.1)
      (hd : stepAt i m k = stepAt z m l) : i = z := by
    obtain ⟨hb,hr⟩ := entered.mp hi
    have hs := (entered.mp hz).2
    by_cases h : 2 ≤ i.1
    · obtain ⟨hp,hᵣ⟩ := hm i.1 hb
      obtain ⟨p,hh,hp'⟩ := hᵣ h i.2 hr
      have hdv : p ∣ stepAt z m l := hd ▸ top_divides hr (by omega) hk hh
      obtain ⟨h₁,h₂⟩ := top_separates hr hs h hp hu hh hp' hdv
      exact Prod.ext h₁.symm h₂.symm
    obtain ⟨h₁,h₂,_⟩ := mem_units.mp hr
    obtain ⟨h₃,h₄,_⟩ := mem_units.mp hs
    exact Prod.ext (by omega) (by omega)
  intro i hi z hz k hk l hL hd
  rcases Nat.le_total z.1 i.1 with h|h
  · exact hl i hi z hz k l hk h hd
  exact (hl z hz i hi l k hL h hd.symm).symm

lemma achieved_first {A : Set ℕ} {v m k : ℕ} {ρ : ℝ}
    (hs : Separated (leaders A v ρ) m) (hk : 0 < k)
    (h : ∃ d : ℕ, IsLeast (↑(options A v ρ m k) : Set ℕ) d) :
    ∃! z, First (leaders A v ρ) z m k := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨b,hb,r,hr,rfl⟩ := options_iff.mp hd.1
  have hz : (b,r) ∈ entries (leaders A v ρ) := entered.mpr ⟨hb,hr⟩
  have hl (i : ℕ × ℕ) (hi : i ∈ entries (leaders A v ρ)) :
      stepAt (b,r) m k ≤ stepAt i m k :=
    hd.2 (options_iff.mpr ⟨_,(entered.mp hi).1,_,(entered.mp hi).2,rfl⟩)
  refine ⟨(b,r),⟨hz,fun i hi hn => lt_of_le_of_ne (hl i hi)
    (fun he => hn (hs _ hi _ hz _ hk _ hk he.symm))⟩,?_⟩
  intro i hi
  by_contra hn
  exact (hi.2 _ hz (Ne.symm hn)).not_ge (hl i hi.1)

theorem unique_winner {A : Set ℕ} {v : ℕ} {ρ ε : ℝ}
    (H : Classification A v ρ ε) (law : LawFor A v) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≥ 2, ∃! z, First (leaders A v ρ) z m k ∧
      ∀ wide : Bool, (wide = true → Input) → Wins A z m k wide := by
  have hp := no_ties (B := leaders A v ρ) fun b hb => law _ (leader_mem.mp hb).1
  filter_upwards [hp,H,classified_wins H] with m hm hc hw k hk
  obtain ⟨d,h₁,_⟩ := (hc k hk false (by simp)).2.2
  obtain ⟨z,hz,hu⟩ := achieved_first hm (by omega : 0 < k) ⟨d,h₁⟩
  exact ⟨z,⟨hz,hw k hk z hz⟩,fun y hy => hu y hy.1⟩

end Steps.Slope.Race
