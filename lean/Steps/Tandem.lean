import Steps.Isolation

/-! Transfers to nearby sequences on the very same sets of integers. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

def Together {ι : Type} (S : Finset ι) (u v : ι → ℕ → ℝ) (z : ι) (s : Bool) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ A : ℝ, 0 ≤ A →
    Thick fun m => Excursion S u z s A B m ∧ Excursion S v z s A B m

theorem Isolated.nearby {ι : Type} {S : Finset ι} {z : ι}
    {u v : ι → ℕ → ℝ} {s : Bool} (h : Isolated S u z s) (hz : z ∈ S)
    (hl : ∀ i ∈ S, ∃ d : ℝ, 0 ≤ d ∧
      ∀ᶠ m : ℕ in atTop, |v i m-u i m| ≤ d*Real.sqrt m) :
    Together S u v z s := by
  obtain ⟨B,hB,h⟩ := h
  choose! d hd using hl
  let D := ∑ i ∈ S, d i
  have h₁ := fun i hi => (hd i hi).1
  have hD : 0 ≤ D := sum_nonneg h₁
  have h₂ : ∀ᶠ m : ℕ in atTop, ∀ i ∈ S, |v i m-u i m| ≤ D*Real.sqrt m := by
    refine (eventually_all_finset S).mpr (fun i hi => ?_)
    filter_upwards [(hd i hi).2] with m hm
    exact hm.trans (mul_le_mul_of_nonneg_right (single_le_sum h₁ hi) (by positivity))
  refine ⟨B+D,add_nonneg hB hD,fun A hA => (h (A+D) (add_nonneg hA hD)).mono ?_⟩
  filter_upwards [h₂] with m hm he
  have ht := he.1
  have h₃ := mul_nonneg hD (Real.sqrt_nonneg (m:ℝ))
  refine ⟨⟨by linarith only [ht,h₃],fun i hi hne => ?_⟩,?_,?_⟩
  · linarith only [he.2 i hi hne,h₃]
  · have hv := hm z hz
    rw [← abs_sign s,abs_le] at hv
    linarith only [ht,hv.2]
  intro i hi hne
  rw [add_mul,add_comm]
  simpa only [sub_zero] using (abs_sub_le (v i m) (u i m) 0).trans
    (_root_.add_le_add (hm i hi) (by simpa only [sub_zero] using he.2 i hi hne :
      |u i m-0| ≤ B*Real.sqrt m))

lemma Together.second {ι : Type} {S : Finset ι} {z : ι}
    {u v : ι → ℕ → ℝ} {s : Bool} (h : Together S u v z s) :
    Isolated S v z s := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,fun A ha => (h A ha).mono (Eventually.of_forall fun _ h => h.2)⟩

end Steps.Slope.Race
