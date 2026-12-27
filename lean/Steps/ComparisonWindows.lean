import Steps.OneSided

/-! A transfer statement for sequences with a common main term. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

noncomputable def residual (w : ℝ) (g : ℕ → ℝ) (v : ℝ) : ℝ :=
  (g ⌊Real.exp v⌋₊ - w * Real.exp v) / Real.sqrt (Real.exp v)

def Follows (w : ℝ) (g : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ v : ℝ, 2 ≤ ⌊Real.exp v⌋₊ → |residual w g v - f v| ≤ C

lemma Follows.add {g h : ℕ → ℝ} {f p : ℝ → ℝ} {w v : ℝ}
    (hg : Follows w g f) (hh : Follows v h p) :
    Follows (w+v) (fun n => g n+h n) (fun x => f x+p x) := by
  obtain ⟨B,hB⟩ := hg
  obtain ⟨C,hC⟩ := hh
  refine ⟨B+C,fun y hy => ?_⟩
  have he : residual (w+v) (fun n => g n+h n) y - (f y + p y) =
      (residual w g y - f y) + (residual v h y - p y) := by unfold residual;ring
  rw [he]
  exact (abs_add_le _ _).trans (_root_.add_le_add (hB y hy) (hC y hy))

lemma follows_sum {ι : Type} (S : Finset ι) (w : ι → ℝ) (g : ι → ℕ → ℝ)
    (f : ι → ℝ → ℝ) (h : ∀ i ∈ S, Follows (w i) (g i) (f i)) :
    Follows (∑ i ∈ S, w i) (fun n => ∑ i ∈ S, g i n) (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [residual]⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma translated {g : ℕ → ℝ} {f : ℝ → ℝ} {w C v T : ℝ} (s : Bool)
    (h : |residual w g (v+T) - f (v+T)| ≤ C)
    (he : |f (v+T)-f v| ≤ 1) :
    |sign s * (residual w g (v+T) - f v)| ≤ C+1 := by
  rw [abs_sign]
  exact (abs_sub_le _ (f (v+T)) _).trans (_root_.add_le_add h he)

lemma compare_real {u v : ℕ → ℝ} {w A y : ℝ} (s : Bool) (ha : 0 ≤ A)
    (h : A < sign s * (residual w v y - residual w u y)) :
    A * Real.sqrt (⌊Real.exp y⌋₊ : ℕ) <
      sign s * (v ⌊Real.exp y⌋₊ - u ⌊Real.exp y⌋₊) := by
  unfold residual at h
  rw [← sub_div,sub_sub_sub_cancel_right,← mul_div_assoc,lt_div_iff₀ (by positivity)] at h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (Nat.floor_le (Real.exp_pos _).le)) ha) h

def Reliable (u v : ℕ → ℝ) (f g : ℝ → ℝ) (s : Bool) (A x : ℝ) : Prop :=
  ∀ T : ℝ, 2 ≤ ⌊Real.exp (x+T)⌋₊ →
    |f (x+T)-f x| ≤ 1 → |g (x+T)-g x| ≤ 1 →
    A * Real.sqrt (⌊Real.exp (x+T)⌋₊ : ℕ) <
      sign s * (v ⌊Real.exp (x+T)⌋₊ - u ⌊Real.exp (x+T)⌋₊)

lemma common_site {u v : ℕ → ℝ} {f g : ℝ → ℝ} {w x A : ℝ} (s : Bool)
    (ha : 0 ≤ A) (hu : Follows w u f) (hv : Follows w v g)
    (hd : Dip f x) (hc : Calm g x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Reliable u v f g s A (x+sign s*t) := by
  obtain ⟨B,hB⟩ := hu
  obtain ⟨C,hC⟩ := hv
  filter_upwards [dominates hd hc s (A+B+C+2)] with t ht
  intro T hm h₁ h₂
  have he := abs_le.mp (translated s (hB _ hm) h₁)
  have hf := abs_le.mp (translated s (hC _ hm) h₂)
  apply compare_real s ha (w := w)
  linarith only [ht,he.2,hf.1]

theorem recurring_extreme {ι : Type} {S : Finset ι} {z : ι}
    {u : ι → ℕ → ℝ} {f : ι → ℝ → ℝ} {w x A : ℝ} (s : Bool)
    (ha : 0 ≤ A) (hz : z ∈ S) (h : ∀ i ∈ S, Follows w (u i) (f i))
    (hr : ∀ i ∈ S, Regular (f i)) (hd : Dip (f z) x)
    (hc : ∀ i ∈ S, i ≠ z → Calm (f i) x) :
    Thick (fun m => ∀ i ∈ S, i ≠ z → A * Real.sqrt m < sign s * (u i m-u z m)) := by
  let P (y : ℝ) := ∀ i ∈ S, i ≠ z → Reliable (u z) (u i) (f z) (f i) s A y
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, P (x+sign s*t) := by
    refine (eventually_all_finset S).mpr ?_
    intro i hi
    by_cases he : i = z
    · exact Eventually.of_forall fun _ hne => False.elim (hne he)
    exact (common_site s ha (h z hz) (h i hi) hd (hc i hi he)).mono (fun _ hv _ => hv)
  obtain ⟨a,d,hd',hle,hw⟩ := arc (P := P) (s := s) (x := x) hp
  refine thick_from_window (M := 2) (x := a) hd' hle hr ?_
  intro T y hy hm ht i hi he
  exact hw y hy i hi he T hm (ht z hz) (ht i hi)

end Steps.Slope.Race
