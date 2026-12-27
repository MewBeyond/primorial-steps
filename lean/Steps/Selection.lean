import Steps.Scale

/-! A finite comparison for any nonempty set of allowed positive reduced steps. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

noncomputable def candidates (A : Set ℕ) (v : ℕ) :=
  (range (4^v)).filter (fun b => 0 < b ∧ b ∈ A)

lemma candidate {A : Set ℕ} {v b : ℕ} :
    b ∈ candidates A v ↔ b < 4^v ∧ 0 < b ∧ b ∈ A := by
  simp [candidates]

noncomputable def leaders (A : Set ℕ) (v : ℕ) (ρ : ℝ) :=
  (candidates A v).filter (fun b => rate b = ρ)

def Plan (A : Set ℕ) (v : ℕ) (ρ ε : ℝ) : Prop :=
  0 < v ∧ 0 < ε ∧ ρ+4*ε ≤ ceilingRate v ∧ (leaders A v ρ).Nonempty ∧
  ∀ b ∈ candidates A v, (rate b = ρ ∧ 4*ε ≤ 1/phi b) ∨ ρ+4*ε ≤ rate b

def LawFor (A : Set ℕ) (v : ℕ) : Prop := ∀ b ∈ candidates A v, Law b

lemma leader_mem {A : Set ℕ} {b v : ℕ} {ρ : ℝ} :
    b ∈ leaders A v ρ ↔ b ∈ candidates A v ∧ rate b = ρ := mem_filter

lemma plan_for {A : Set ℕ} {v b : ℕ} (hv : 0 < v)
    (hb : b ∈ candidates A v) (hr : rate b < ceilingRate v) :
    ∃ ρ ε : ℝ, Plan A v ρ ε := by
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image (candidates A v) rate ⟨b,hb⟩
  let ρ := rate u
  let gap (t : ℕ) := if rate t = ρ then 1/phi t else rate t - ρ
  have hpos (t : ℕ) (ht : t ∈ candidates A v) : 0 < gap t := by
    unfold gap
    split
    · exact one_div_pos.mpr (phi_pos (candidate.mp ht).2.1)
    · rename_i hn
      exact sub_pos.mpr (lt_of_le_of_ne (hm t ht) (Ne.symm hn))
  obtain ⟨z,hz,hz'⟩ := Finset.exists_min_image (candidates A v) gap ⟨b,hb⟩
  have hs : ρ < ceilingRate v := (hm b hb).trans_lt hr
  let ε := min (gap z) (ceilingRate v - ρ) / 4
  have hε : 0 < ε := div_pos (lt_min (hpos z hz) (sub_pos.mpr hs)) (by norm_num)
  have hh : 4*ε ≤ gap z ∧ ρ+4*ε ≤ ceilingRate v := by
    have hl := min_le_left (gap z) (ceilingRate v-ρ)
    have hr' := min_le_right (gap z) (ceilingRate v-ρ)
    unfold ε
    constructor <;> linarith only [hl,hr']
  refine ⟨ρ,ε,hv,hε,hh.2,⟨u,leader_mem.mpr ⟨hu,rfl⟩⟩,?_⟩
  intro t ht
  have hl := hh.1.trans (hz' t ht)
  by_cases he : rate t = ρ
  · exact .inl ⟨he,by simpa only [gap,if_pos he] using hl⟩
  simp only [gap,if_neg he] at hl
  exact .inr (by linarith only [hl])

lemma exists_plan {A : Set ℕ} (hA : ∃ b : ℕ, 0 < b ∧ b ∈ A) :
    ∃ (v : ℕ) (ρ ε : ℝ), Plan A v ρ ε := by
  obtain ⟨b,hb,h⟩ := hA
  have hp : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨u,hu⟩ := (eventually_scale hp (rate b)).exists
  let v := u+b
  have hv : 0 < v := by unfold v; omega
  have h₁ : b < 4^v :=
    (show b ≤ v by unfold v; omega).trans_lt (Nat.lt_pow_self (by decide : 1 < 4))
  have h₂ : rate b < ceilingRate v := by
    have h' : (u : ℝ) ≤ v := by exact_mod_cast (show u ≤ v by unfold v; omega)
    unfold ceilingRate
    rw [mul_comm]
    exact hu.trans_le (mul_le_mul_of_nonneg_left h' hp.le)
  exact ⟨v, plan_for hv (candidate.mpr ⟨h₁,hb,h⟩) h₂⟩

end Steps.Slope
