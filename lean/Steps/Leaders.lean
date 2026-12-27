import Steps.Selection

/-! Only the least rates and starts below the length survive. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

open Filter

def InRange (m a b : ℕ) : Prop := top m a b ≤ m^2 ∨ Input

lemma guarded_cap {v : ℕ} (hv : 0 < v) :
    ∀ᶠ m : ℕ in atTop, ∀ a b S : ℕ, 0 < a → 0 < b → a.Coprime b →
      0 < S → S ≤ (4^v)^m → Covers m a b S → InRange m a b → top m a b ≤ m^2 := by
  by_cases h : Input
  · filter_upwards [eventual_cap hv h] with m hm a b S ha hb hc hp hu hs _
    exact hm a b S ha hb hc hp hu hs
  exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ he => he.resolve_right h

theorem select_leaders {A : Set ℕ} {v : ℕ} {ρ ε : ℝ}
    (plan : Plan A v ρ ε) (law : LawFor A v) :
    ∀ᶠ m : ℕ in atTop, ∀ a b S : ℕ, 0 < a → 0 < b → b ∈ A → a.Coprime b →
      0 < S → Real.log (S : ℝ) ≤ (ρ+ε)*m → Covers m a b S → InRange m a b →
      b ∈ leaders A v ρ ∧ a < m := by
  obtain ⟨hv,hε,hv',_,hp⟩ := plan
  have h : ∀ᶠ m : ℕ in atTop, ∀ b ∈ candidates A v, ∀ a M : ℕ,
      a.Coprime b → top m a b ≤ factor v*m → 0 < M → (∀ i < m, a+i*b ∣ M) →
      (rate b + (if m ≤ a then 1/phi b else 0) - ε)*m ≤ Real.log (M : ℝ) :=
    (eventually_all_finset _).mpr fun b hb => moving_lower (candidate.mp hb).2.1
      (law b hb) (factor_pos v) hε
  have hl : ρ+ε+ε < ceilingRate v := by linarith only [hv',hε]
  filter_upwards [guarded_cap hv,affordable hε hl,h, eventually_ge_atTop 1]
    with m hcap hsave hlower hm a b S ha hb hA hc hS hs hu hr
  have hw : S ≤ (4^v)^m := log_bound hS (hs.trans
    (mul_le_mul_of_nonneg_right (by linarith : ρ+ε ≤ ceilingRate v) (Nat.cast_nonneg _)))
  have ht := hcap a b S ha hb hc hS hw hu hr
  obtain ⟨hb',ht',M,hM,hd,hM'⟩ := hsave a b S ha hc hS hs hu ht
  have hg := candidate.mpr (show b < 4^v ∧ 0 < b ∧ b ∈ A from ⟨hb',hb,hA⟩)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hc' := le_of_mul_le_mul_right ((hlower b hg a M hc ht' hM hd).trans hM') hm'
  have hbns : 0 ≤ (if m ≤ a then 1/phi b else (0:ℝ)) := by
    split
    · exact (one_div_pos.mpr (phi_pos hb)).le
    exact le_rfl
  rcases hp b hg with ⟨he,hbonus⟩ | hbad
  · refine ⟨leader_mem.mpr ⟨hg,he⟩,?_⟩
    by_contra! hlate
    rw [if_pos hlate] at hc'
    linarith only [hc',he,hbonus,hε]
  linarith only [hc',hbns,hbad,hε]

lemma weight_budget {k m a b g : ℕ} {θ : ℝ} (hk : 0 < k) (hb : 0 < b) (hg : 0 < g)
    (hd : weight k m a b ^ k ∣ g)
    (hw : Real.log ((g*b : ℕ) : ℝ) ≤ k*(θ*m)) :
    Real.log (weight k m a b : ℝ) ≤ θ*m := by
  have hu := (Nat.le_of_dvd hg hd).trans (Nat.le_mul_of_pos_right g hb)
  have ht : 0 < (weight k m a b : ℝ) := by exact_mod_cast weight_pos _ _ _ _
  have h := (Real.log_le_log (show (0:ℝ) < (weight k m a b : ℝ)^k by positivity)
    (show (weight k m a b : ℝ)^k ≤ ((g*b : ℕ) : ℝ) by exact_mod_cast hu)).trans hw
  rw [Real.log_pow] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast hk)

end Steps.Slope
