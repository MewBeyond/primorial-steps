import Steps.Choice

/-! Identification of the finite selection with a global minimum. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

open Filter

lemma outside_rate {b v : ℕ} (hb : 0 < b) (he : 4^v ≤ b) (hp : Law b) :
    ceilingRate v ≤ rate b := by
  by_contra! h
  let ε := (ceilingRate v-rate b)/3
  have hε : 0 < ε := by unfold ε; linarith
  have hc : rate b+ε+ε < ceilingRate v := by unfold ε; linarith
  obtain ⟨m,hm,hu,hs⟩ := ((eventually_ge_atTop (4*(b+1))).and
    ((initial_upper hb hp hε).and (affordable hε hc))).exists
  have hw := hu 1 (one_unit hb)
  have ht := early_cost (k := 2) hm le_rfl (by decide : 0 < 1) hb (Nat.coprime_one_left b)
    (by omega)
  rw [← ht] at hw
  have hr : top m 1 b ≤ m^2 := (within_low hm (by omega : 1 ≤ m) false).resolve_right
    (by decide)
  exact he.not_gt (hs 1 b _ (by decide) (Nat.coprime_one_left b)
    (weight_pos _ _ _ _) hw (weight_cover le_rfl (by decide) m b) hr).1

def best (A : Set ℕ) (b : ℕ) : Prop :=
  0 < b ∧ b ∈ A ∧ ∀ u ∈ A, 0 < u → rate b ≤ rate u

theorem global_leaders {A : Set ℕ} {v : ℕ} {ρ ε : ℝ}
    (plan : Plan A v ρ ε) (law : ∀ b : ℕ, 0 < b → b ∈ A → Law b) (b : ℕ) :
    b ∈ leaders A v ρ ↔ best A b := by
  obtain ⟨_,he,hv,⟨z,hz⟩,hl⟩ := plan
  have hu (u : ℕ) (hA : u ∈ A) (hp : 0 < u) :
      u ∈ leaders A v ρ ∨ ρ < rate u := by
    rcases lt_or_ge u (4^v) with h | h
    · have hh := candidate.mpr (show u < 4^v ∧ 0 < u ∧ u ∈ A from ⟨h,hp,hA⟩)
      rcases hl u hh with h' | h'
      · exact .inl (leader_mem.mpr ⟨hh,h'.1⟩)
      exact .inr (by linarith only [h',he])
    exact .inr ((show ρ < ceilingRate v by linarith only [hv,he]).trans_le
      (outside_rate hp h (law u hp hA)))
  constructor
  · intro h
    obtain ⟨ht,hr⟩ := leader_mem.mp h
    refine ⟨(candidate.mp ht).2.1,(candidate.mp ht).2.2,fun u hA hp => ?_⟩
    rw [hr]
    exact (hu u hA hp).elim (fun hl' => (leader_mem.mp hl').2.symm.le) LT.lt.le
  rintro ⟨hp,hA,h⟩
  obtain ⟨hz,hz'⟩ := leader_mem.mp hz
  have hmin := h z (candidate.mp hz).2.2 (candidate.mp hz).2.1
  exact (hu b hA hp).resolve_right (hmin.trans_eq hz').not_gt

end Steps.Slope
