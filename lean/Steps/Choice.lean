import Steps.Band

/-! Exact minimum and choice of window for an arbitrary set of positive slopes. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

open Filter

lemma candidate_budget {A : Set ℕ} {v : ℕ} {ρ ε : ℝ}
    (plan : Plan A v ρ ε) (law : LawFor A v) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≥ 2, ∀ d ∈ options A v ρ m k, Budget (ρ+ε) m k d := by
  have hε : 0 < ε/2 := by linarith only [plan.2.1]
  have he : ∀ᶠ m : ℕ in atTop, ∀ b ∈ candidates A v, ∀ r ∈ units b,
      Real.log (cost m r b : ℝ) ≤ (rate b + ε/2)*m :=
    (eventually_all_finset _).mpr (fun b hb =>
      initial_upper (candidate.mp hb).2.1 (law b hb) hε)
  filter_upwards [he,eventually_scale hε (ceilingRate v)] with m hm hs k hk d hd
  obtain ⟨b,hb,r,hr,rfl⟩ := options_iff.mp hd
  obtain ⟨hb,he⟩ := leader_mem.mp hb
  have h := hm b hb r hr
  rw [he] at h
  obtain ⟨h₁,h₂,_⟩ := candidate.mp hb
  have h₃ := Real.log_le_log (by exact_mod_cast h₂ : (0:ℝ) < b)
    (show (b : ℝ) ≤ ((4^v : ℕ) : ℝ) by exact_mod_cast h₁.le)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h₃
  have hp := cost_pos m r b
  unfold Budget
  rw [Nat.cast_mul,Nat.cast_pow, Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have h₄ := (h₃.trans hs.le).trans (le_mul_of_one_le_left
    (mul_nonneg hε.le (Nat.cast_nonneg _)) hk')
  linarith only [h₄, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

lemma budget_mono {d d' m k : ℕ} {θ : ℝ} (hd : 0 < d) (hle : d ≤ d')
    (h : Budget θ m k d') : Budget θ m k d :=
  (Real.log_le_log (by exact_mod_cast hd : (0:ℝ) < d)
    (show (d : ℝ) ≤ d' by exact_mod_cast hle)).trans h

lemma choice_lower {A : Set ℕ} {v m k d : ℕ} {ρ ε : ℝ} {wide : Bool}
    (h : Band A v ρ ε m k wide) (hw : Budget (ρ+ε) m k d)
    (hd : d ∈ allowed A m k wide) : ∃ u ∈ options A v ρ m k, u ≤ d := by
  obtain ⟨a,b,g,ha,hb,hA,hc,hg,rfl,hf⟩ := hd
  obtain ⟨hu,_,_,hc'⟩ := (h a b g ha hb hA hc hg hw).mp hf
  obtain ⟨r,hr,_,_,hl⟩ := reduce_start (m := m) ha hb hc
  exact ⟨_,options_iff.mpr ⟨b,hu,r,hr,rfl⟩,
    Nat.mul_le_mul_right _ (Nat.le_of_dvd hg (dvd_trans (pow_dvd_pow_of_dvd hl k) hc'))⟩

def Classification (A : Set ℕ) (v : ℕ) (ρ ε : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ k ≥ 2, ∀ wide : Bool, (wide = true → Input) →
    Band A v ρ ε m k wide ∧
    (∀ d ∈ options A v ρ m k, Budget (ρ+ε) m k d ∧ d ∈ allowed A m k wide) ∧
    ∃ d : ℕ, IsLeast (↑(options A v ρ m k) : Set ℕ) d ∧ IsLeast (allowed A m k wide) d

theorem classification {A : Set ℕ} {v : ℕ} {ρ ε : ℝ}
    (plan : Plan A v ρ ε) (law : LawFor A v) : Classification A v ρ ε := by
  unfold Classification
  filter_upwards [bands plan law,candidate_budget plan law,eventually_ge_atTop (4*(4^v+1))]
    with m hband hbudget hm k hk wide hw
  have h := hband k hk wide hw
  have sub := options_realized (A := A) (ρ := ρ) hm hk wide
  refine ⟨h,fun d hd => ⟨hbudget k hk d hd,sub hd⟩,?_⟩
  obtain ⟨b,hb⟩ := plan.2.2.2.1
  have hp := (candidate.mp (leader_mem.mp hb).1).2.1
  have hn : (options A v ρ m k).Nonempty := ⟨_,options_iff.mpr ⟨b,hb,1,one_unit hp,rfl⟩⟩
  let u := (options A v ρ m k).min' hn
  have hu : u ∈ options A v ρ m k := Finset.min'_mem _ _
  have hl : ∀ d ∈ options A v ρ m k, u ≤ d := fun d hd => Finset.min'_le _ d hd
  refine ⟨u,⟨hu,fun {_} hd => hl _ hd⟩, sub hu, ?_⟩
  intro d hd
  by_contra! ht
  have hp : 0 < d := by
    obtain ⟨_,_,_,_,hb,_,_,hg,rfl,_⟩ := hd
    exact Nat.mul_pos hg hb
  obtain ⟨z,hz,he⟩ := choice_lower h (budget_mono hp ht.le (hbudget k hk u hu)) hd
  exact ht.not_ge ((hl z hz).trans he)

theorem any_set {A : Set ℕ} (hA : ∃ b : ℕ, 0 < b ∧ b ∈ A)
    (law : ∀ b : ℕ, 0 < b → b ∈ A → Law b) :
    ∃ (v : ℕ) (ρ ε : ℝ), Plan A v ρ ε ∧ Classification A v ρ ε := by
  obtain ⟨v,ρ,ε,h⟩ := exists_plan hA
  exact ⟨v,ρ,ε,h,classification h fun b hb =>
    law b (candidate.mp hb).2.1 (candidate.mp hb).2.2⟩

end Steps.Slope
