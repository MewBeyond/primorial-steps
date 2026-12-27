import Steps.Sampling

/-! Each reduced residue gives a different logarithmic shift. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

def entries (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  B.biUnion (fun b => (units b).image (Prod.mk b))

lemma entered {B : Finset ℕ} {i : ℕ × ℕ} :
    i ∈ entries B ↔ i.1 ∈ B ∧ i.2 ∈ units i.1 := by
  rcases i with ⟨b,r⟩
  simp [entries]

lemma distinct_marks {b r d u : ℕ} (hr : r ∈ units b) (hu : u ∈ units d)
    (he : mark b r = mark d u) : b = d ∧ r = u := by
  obtain ⟨hr,hr',hc⟩ := mem_units.mp hr
  obtain ⟨hu,hu',hc'⟩ := mem_units.mp hu
  have hb : 0 < b := by omega
  have hd : 0 < d := by omega
  have h := Real.log_injOn_pos (show (r:ℝ)/b ∈ Set.Ioi 0 from by
    rw [Set.mem_Ioi];positivity) (show (u:ℝ)/d ∈ Set.Ioi 0 from by
    rw [Set.mem_Ioi];positivity) he
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have hh : r*d = u*b := by exact_mod_cast h
  have h₁ := hc.symm.dvd_of_dvd_mul_left (show b ∣ r*d by rw [hh];exact dvd_mul_left _ _)
  have h₂ := hc'.symm.dvd_of_dvd_mul_left (show d ∣ u*b by rw [← hh];exact dvd_mul_left _ _)
  obtain rfl := Nat.dvd_antisymm h₁ h₂
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hb hh⟩

noncomputable def logCost (i : ℕ × ℕ) (m : ℕ) : ℝ := Real.log (cost m i.2 i.1 : ℝ)

lemma aggregate {B : Finset ℕ} (h : Signals B) {i : ℕ × ℕ} (hi : i ∈ entries B) :
    ∃ f : ℝ → ℝ, Follows (rate i.1) (logCost i) f ∧ Regular f ∧
      Dip f (mark i.1 i.2) ∧ ∀ x : ℝ, x ≠ mark i.1 i.2 → Calm f x := by
  obtain ⟨hb,hr⟩ := entered.mp hi
  have hp := (mem_units.mp hr).1.trans_le (mem_units.mp hr).2.1
  have h₁ := h i.1 hb i.2 hr
  choose! f hf using h₁
  refine ⟨fun y => ∑ j ∈ units i.1, f j y,?_,?_,?_,?_⟩
  · have hh := follows_sum (units i.1) (slotRate i.1) (theta i.1 i.2) f
      (fun j hj => sampled hp (mem_units.mp hj).1 (hf j hj))
    obtain ⟨C,hC⟩ := hh
    refine ⟨C,fun y hy => ?_⟩
    have hz := hC y hy
    unfold residual at *
    rw [logCost,split_log hr (by omega : 0 < ⌊Real.exp y⌋₊),rate,Finset.sum_div]
    exact hz
  · exact regular_sum _ _ (fun j hj => (hf j hj).1)
  · exact dip_sum _ _ hr ((hf _ hr).2.2.1 rfl)
      (fun j hj hne => (hf j hj).2.1 _ (.inl hne))
  intro x hx
  exact calm_sum _ _ (fun j hj => (hf j hj).2.1 x (.inr hx))

def Same (B : Finset ℕ) (ρ : ℝ) : Prop := ∀ b ∈ B, rate b = ρ

def Margin (B : Finset ℕ) (z : ℕ × ℕ) (s : Bool) (A : ℝ) (m : ℕ) : Prop :=
  ∀ i ∈ entries B, i ≠ z → A * Real.sqrt m < sign s * (logCost i m - logCost z m)

theorem every_residue {B : Finset ℕ} {ρ A : ℝ} {z : ℕ × ℕ}
    (he : Same B ρ) (h : Signals B) (hz : z ∈ entries B)
    (s : Bool) (hA : 0 ≤ A) : Thick (Margin B z s A) := by
  have ha (i : ℕ × ℕ) (hi : i ∈ entries B) := aggregate h hi
  choose! f hf using ha
  refine recurring_extreme (u := logCost) (f := f) (w := ρ) s hA hz (fun i hi => ?_)
    (fun i hi => (hf i hi).2.1) (hf z hz).2.2.1 ?_
  · rw [← he _ (entered.mp hi).1]
    exact (hf i hi).1
  intro i hi hne
  apply (hf i hi).2.2.2
  intro eq
  obtain ⟨h₁,h₂⟩ := distinct_marks (entered.mp hz).2 (entered.mp hi).2 eq
  exact hne (Prod.ext h₁.symm h₂.symm)

end Steps.Slope.Race
