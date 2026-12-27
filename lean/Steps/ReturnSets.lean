import Steps.ClassLogs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Uniform local control in measure. Finitely many profiles can be translated
    at once. We use outer measure, so exceptional sets need no regularity. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

def Net (P : ℝ → Prop) : Prop :=
  ∃ S : Finset (Set ℝ), (∀ x : ℝ, ∃ U ∈ S, x ∈ U) ∧
    ∀ U ∈ S, ∀ x ∈ U, ∀ y ∈ U, P (x-y)

lemma net_trivial {P : ℝ → Prop} (h : ∀ t, P t) : Net P := by
  refine ⟨{Set.univ},fun x => ⟨Set.univ,by simp,Set.mem_univ x⟩,?_⟩
  exact fun _ _ _ _ _ _ => h _

lemma Net.mono {P Q : ℝ → Prop} (hp : Net P) (h : ∀ t, P t → Q t) : Net Q := by
  obtain ⟨S,hs,hp⟩ := hp
  exact ⟨S,hs,fun U hU x hx y hy => h _ (hp U hU x hx y hy)⟩

lemma Net.both {P Q : ℝ → Prop} (hp : Net P) (hq : Net Q) :
    Net (fun t => P t ∧ Q t) := by
  obtain ⟨S,hs,hp⟩ := hp
  obtain ⟨T,ht,hq⟩ := hq
  refine ⟨(S ×ˢ T).image (fun p => p.1 ∩ p.2),?_,?_⟩
  · intro x
    obtain ⟨U,hu,hx⟩ := hs x
    obtain ⟨V,hv,hy⟩ := ht x
    exact ⟨U ∩ V,mem_image.mpr ⟨(U,V),mem_product.mpr ⟨hu,hv⟩,rfl⟩,hx,hy⟩
  intro W hw x hx y hy
  obtain ⟨⟨U,V⟩,hh,rfl⟩ := mem_image.mp hw
  obtain ⟨hu,hv⟩ := mem_product.mp hh
  exact ⟨hp U hu x hx.1 y hy.1,hq V hv x hx.2 y hy.2⟩

lemma Net.frequent {P : ℝ → Prop} (hp : Net P) :
    ∃ L : ℝ, 0 < L ∧ ∀ Y : ℝ, ∃ T ∈ Set.Icc Y (Y+L), P T := by
  obtain ⟨S,hs,hp⟩ := hp
  have hchoice (U : Set ℝ) : ∃ r : ℝ, U.Nonempty → r ∈ U := by
    by_cases h : U.Nonempty
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun hu => False.elim (h hu)⟩
  choose r hr using hchoice
  let D := ∑ U ∈ S, |r U|
  have hD : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2*D+1,by linarith,fun Y => ?_⟩
  obtain ⟨U,hU,hx⟩ := hs (Y+D)
  have hu : |r U| ≤ D := single_le_sum (f := fun V => |r V|) (fun _ _ => abs_nonneg _) hU
  have ht := abs_le.mp hu
  exact ⟨Y+D-r U,⟨by linarith,by linarith⟩,hp U hU _ hx _ (hr U ⟨_,hx⟩)⟩

def bad (f : ℝ → ℝ) (e t x : ℝ) :=
  {y ∈ Set.Icc x (x+1) | e < |f (y+t)-f y|}

def Regular (f : ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ δ : ℝ, 0 < δ →
    Net (fun t => ∀ x, volume (bad f e t x) ≤ ENNReal.ofReal δ)

lemma budget_union {U V : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hu : volume U ≤ ENNReal.ofReal (δ/2)) (hv : volume V ≤ ENNReal.ofReal (δ/2)) :
    volume (U ∪ V) ≤ ENNReal.ofReal δ := by
  refine (measure_union_le _ _).trans ((_root_.add_le_add hu hv).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

lemma Regular.add {f g : ℝ → ℝ} (hf : Regular f) (hg : Regular g) :
    Regular (fun y => f y + g y) := by
  intro e he δ hδ
  refine ((hf (e/2) (by positivity) (δ/2) (by positivity)).both
    (hg (e/2) (by positivity) (δ/2) (by positivity))).mono ?_
  rintro t ⟨ht,ht'⟩ x
  refine le_trans (measure_mono ?_) (budget_union hδ (ht x) (ht' x))
  rintro y ⟨hy,hh⟩
  by_cases h : e/2 < |f (y+t)-f y|
  · exact .inl ⟨hy,h⟩
  refine .inr ⟨hy,?_⟩
  rw [show f (y+t) + g (y+t) - (f y + g y) =
    f (y+t)-f y + (g (y+t)-g y) by ring] at hh
  linarith only [hh,h,abs_add_le (f (y+t)-f y) (g (y+t)-g y)]

lemma regular_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Regular (f i)) : Regular (fun y => ∑ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty =>
    intro e he δ hδ
    apply net_trivial
    intro t x
    simp [bad,he.not_gt]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

def failures {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (t x : ℝ) :=
  ⋃ c ∈ S, bad (f c) 1 t x

lemma joint {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, Regular (f i)) (δ : ℝ) (hδ : 0 < δ) :
    Net (fun t => ∀ x, volume (failures S f t x) ≤ ENNReal.ofReal δ) := by
  induction S using Finset.induction_on generalizing δ with
  | empty => exact net_trivial (by simp [failures])
  | @insert i s hi ih =>
    refine (((hf i (mem_insert_self _ _)) 1 (by norm_num) (δ/2) (by positivity)).both
      (ih (fun j hj => hf j (mem_insert_of_mem hj)) (δ/2) (by positivity))).mono ?_
    rintro t ⟨ht,ht'⟩ x
    simpa only [failures,Finset.set_biUnion_insert] using budget_union hδ (ht x) (ht' x)

end Steps.Slope.Race
