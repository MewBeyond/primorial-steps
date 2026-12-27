import Steps.Centered

/-! Unbounded excursion of a single coordinate with a fixed bound for the others. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

def Excursion {ι : Type} (S : Finset ι) (u : ι → ℕ → ℝ) (z : ι) (s : Bool)
    (A B : ℝ) (m : ℕ) : Prop :=
  A*Real.sqrt m < -(sign s * u z m) ∧ ∀ i ∈ S, i ≠ z → |u i m| ≤ B*Real.sqrt m

def Isolated {ι : Type} (S : Finset ι) (u : ι → ℕ → ℝ) (z : ι) (s : Bool) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ A : ℝ, 0 ≤ A → Thick (Excursion S u z s A B)

lemma recurring_isolated {ι : Type} {S : Finset ι} {z : ι}
    {u : ι → ℕ → ℝ} {f : ι → ℝ → ℝ} {x : ℝ} (s : Bool)
    (hz : z ∈ S) (h : ∀ i ∈ S, Follows 0 (u i) (f i))
    (hr : ∀ i ∈ S, Regular (f i)) (hd : Dip (f z) x)
    (hc : ∀ i ∈ S, i ≠ z → Calm (f i) x) :
    Isolated S u z s := by
  have hb (i : ι) (hi : i ∈ S.erase z) :=
    calm_bound s (h i (mem_erase.mp hi).2) (hc _ (mem_erase.mp hi).2 (mem_erase.mp hi).1)
  choose! K hk using hb
  have hK := fun i hi => (hk i hi).1
  refine ⟨∑ i ∈ S.erase z, K i,sum_nonneg hK,fun A ha => ?_⟩
  have hv : Follows 0 (fun _ => 0) (fun _ => 0) := ⟨0,by simp [residual]⟩
  have hg : Calm (fun _ => 0) x := fun _ => ⟨0, by simp⟩
  let P (y : ℝ) :=
    Reliable (u z) (fun _ => 0) (f z) (fun _ => 0) s A y ∧
    ∀ i ∈ S.erase z, StableAt (u i) (f i) (K i) y
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, P (x+sign s*t) :=
    (common_site s ha (h z hz) hv hd hg).and ((eventually_all_finset _).mpr
      fun i hi => (hk _ hi).2)
  obtain ⟨a,d,hd',hle,hw⟩ := arc (P := P) (s := s) (x := x) hp
  refine thick_from_window (M := 2) (x := a) hd' hle hr ?_
  intro T y hy hm ht
  constructor
  · simpa only [zero_sub,mul_neg] using (hw y hy).1 T hm (ht z hz) (by simp)
  intro i hi he
  have hi' := mem_erase.mpr ⟨he,hi⟩
  exact ((hw y hy).2 i hi' T hm (ht i hi)).trans (mul_le_mul_of_nonneg_right
    (single_le_sum hK hi') (by positivity))

noncomputable def deviation (i : ℕ × ℕ) := center (rate i.1) (logCost i)

theorem one_coordinate {B : Finset ℕ} {z : ℕ × ℕ} (h : Signals B) (hz : z ∈ entries B)
    (s : Bool) : Isolated (entries B) deviation z s := by
  have ha (i : ℕ × ℕ) (hi : i ∈ entries B) := aggregate h hi
  choose! f hf using ha
  refine recurring_isolated (f := f) s hz (fun i hi => (hf i hi).1.centered)
    (fun i hi => (hf i hi).2.1) (hf z hz).2.2.1 ?_
  intro i hi hne
  apply (hf i hi).2.2.2
  intro eq
  obtain ⟨h₁,h₂⟩ := distinct_marks (entered.mp hz).2 (entered.mp hi).2 eq
  exact hne (Prod.ext h₁.symm h₂.symm)

end Steps.Slope.Race
