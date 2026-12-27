import Steps.Returns

/-! A singularity visible in just one summand. Both sides of the singularity matter. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

def sign (s : Bool) : ℝ := if s then 1 else -1

lemma abs_sign (s : Bool) (u : ℝ) : |sign s * u| = |u| := by
  cases s <;> simp [sign]

def Calm (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ s : Bool, ∃ B : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, |f (x+sign s*t)| ≤ B

def Dip (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ s : Bool, ∀ A : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, sign s * f (x+sign s*t) < A

lemma Calm.add {f g : ℝ → ℝ} {x : ℝ} (hf : Calm f x) (hg : Calm g x) :
    Calm (fun y => f y + g y) x := by
  intro s
  obtain ⟨B,hB⟩ := hf s
  obtain ⟨C,hC⟩ := hg s
  refine ⟨B+C,?_⟩
  filter_upwards [hB,hC] with t ht hu
  exact (abs_add_le _ _).trans (_root_.add_le_add ht hu)

lemma calm_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) {x : ℝ}
    (h : ∀ i ∈ S, Calm (f i) x) : Calm (fun y => ∑ i ∈ S, f i y) x := by
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨0,by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma dip_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) {x : ℝ} {j : ι}
    (hj : j ∈ S) (hd : Dip (f j) x) (h : ∀ i ∈ S, i ≠ j → Calm (f i) x) :
    Dip (fun y => ∑ i ∈ S, f i y) x := by
  intro s A
  obtain ⟨B,hB⟩ := calm_sum (S.erase j) f
    (fun i hi => h i (mem_erase.mp hi).2 (mem_erase.mp hi).1) s
  filter_upwards [hB, hd s (A-B)] with t ht hu
  rw [← add_sum_erase _ _ hj,mul_add]
  rw [← abs_sign s] at ht
  exact (add_lt_add_of_lt_of_le hu (le_trans (le_abs_self _) ht)).trans_eq (sub_add_cancel A B)

lemma dominates {f g : ℝ → ℝ} {x : ℝ} (hd : Dip f x) (hg : Calm g x)
    (s : Bool) (A : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, A < sign s * (g (x+sign s*t) - f (x+sign s*t)) := by
  obtain ⟨B,hB⟩ := hg s
  filter_upwards [hB,hd s (-B-A)] with t ht hu
  rw [← abs_sign s,abs_le] at ht
  rw [mul_sub]
  linarith only [ht.1,hu]

lemma arc {P : ℝ → Prop} {s : Bool} {x : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, P (x+sign s*t)) :
    ∃ u w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ y ∈ Set.Ioo u (u+w), P y := by
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  let w := min d 1
  have hw : 0 < w := lt_min hd zero_lt_one
  have h₁ : w ≤ 1 := min_le_right _ _
  have h₂ : w ≤ d := min_le_left _ _
  have hu (t : ℝ) (ht : 0 < t) (ht' : t < w) : P (x+sign s*t) := by
    apply hh
    · rw [Real.dist_eq,sub_zero,abs_of_pos ht]
      exact ht'.trans_le h₂
    exact ht
  cases s
  · refine ⟨x-w,w,hw,h₁,?_⟩
    rintro y ⟨hy,hz⟩
    simpa [sign] using hu (x-y) (by linarith) (by linarith)
  refine ⟨x,w,hw,h₁,?_⟩
  rintro y ⟨hy,hz⟩
  simpa [sign] using hu (y-x) (by linarith) (by linarith)

end Steps.Slope.Race
