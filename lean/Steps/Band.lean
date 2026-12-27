import Steps.Leaders

/-! Classification and finite candidate steps for an arbitrary prescribed set
    of reduced differences. Set wide to false for the quadratic version. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

open Filter

def Within (wide : Bool) (m a b : ℕ) : Prop := top m a b ≤ m^2 ∨ wide = true

def Budget (θ : ℝ) (m k d : ℕ) : Prop := Real.log (d : ℝ) ≤ k*(θ*m)

def Band (A : Set ℕ) (v : ℕ) (ρ ε : ℝ) (m k : ℕ) (wide : Bool) : Prop :=
  ∀ a b g : ℕ, 0 < a → 0 < b → b ∈ A → a.Coprime b → 0 < g →
    Budget (ρ+ε) m k (g*b) →
    (Progression k m (g*a) (g*b) ∧ Within wide m a b ↔
      b ∈ leaders A v ρ ∧ a < m ∧ Full k g ∧ cost m a b ^ k ∣ g)

def allowed (A : Set ℕ) (m k : ℕ) (wide : Bool) : Set ℕ :=
  {d | ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ b ∈ A ∧ a.Coprime b ∧ 0 < g ∧ d = g*b ∧
    Progression k m (g*a) (g*b) ∧ Within wide m a b}

noncomputable def options (A : Set ℕ) (v : ℕ) (ρ : ℝ) (m k : ℕ) :=
  (leaders A v ρ).biUnion (fun b => (units b).image (fun r => cost m r b ^ k * b))

lemma options_iff {A : Set ℕ} {v : ℕ} {ρ : ℝ} {m k d : ℕ} :
    d ∈ options A v ρ m k ↔
    ∃ b ∈ leaders A v ρ, ∃ r ∈ units b, cost m r b ^ k * b = d := by
  simp only [options,mem_biUnion,mem_image]

lemma within_low {m a b : ℕ} (hm : 4*(b+1) ≤ m) (ha : a ≤ m) (wide : Bool) :
    Within wide m a b := by
  refine .inl ?_
  unfold top
  nlinarith [Nat.mul_le_mul_right m hm,Nat.mul_le_mul_right b (Nat.sub_le m 1)]

theorem bands {A : Set ℕ} {v : ℕ} {ρ ε : ℝ}
    (plan : Plan A v ρ ε) (law : LawFor A v) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≥ 2, ∀ wide : Bool, (wide = true → Input) →
      Band A v ρ ε m k wide := by
  filter_upwards [select_leaders plan law, eventually_ge_atTop (4*(4^v+1))]
    with m hselect hm k hk wide hw a b g ha hb hA hc hg hcost
  have hpow : 0 < (4:ℕ)^v := by positivity
  have hsmall (h : b ∈ leaders A v ρ) : 4*(b+1) ≤ m := by
    have := (candidate.mp (leader_mem.mp h).1).1
    omega
  constructor
  · rintro ⟨hf,hr⟩
    obtain ⟨hg',hd⟩ := (shape_iff (by omega : 2 ≤ m) ha hc hg).mp hf
    have ht := weight_budget (by omega : 0 < k) hb hg hd hcost
    obtain ⟨h₁,h₂⟩ := hselect a b _ ha hb hA hc (weight_pos _ _ _ _) ht
      (weight_cover hk ha m b) (Or.imp_right hw hr)
    rw [early_cost (hsmall h₁) hk ha hb hc h₂.le] at hd
    exact ⟨h₁,h₂,hg',hd⟩
  rintro ⟨h₁,h₂,hg',hd⟩
  rw [← early_cost (hsmall h₁) hk ha hb hc h₂.le] at hd
  exact ⟨(shape_iff (by omega) ha hc hg).mpr ⟨hg',hd⟩, within_low (hsmall h₁) h₂.le wide⟩

lemma options_realized {A : Set ℕ} {v m k : ℕ} {ρ : ℝ} (hm : 4*(4^v+1) ≤ m)
    (hk : 2 ≤ k) (wide : Bool) : (↑(options A v ρ m k) : Set ℕ) ⊆ allowed A m k wide := by
  intro d hd
  obtain ⟨b,hb,r,hr,rfl⟩ := options_iff.mp hd
  obtain ⟨hu,hb',hA⟩ := candidate.mp (leader_mem.mp hb).1
  obtain ⟨hr',hl,hc⟩ := mem_units.mp hr
  have he : 4*(b+1) ≤ m := by omega
  have h := (shape_least (k := k) (by omega : 2 ≤ m) hr' hc).1
  rw [early_cost he hk hr' hb' hc (by omega)] at h
  exact ⟨r,b,_,hr',hb',hA,hc,h.1,rfl,h.2,within_low he (by omega) wide⟩

end Steps.Slope
