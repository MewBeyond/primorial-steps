import Steps.LogCells

/-! A common local observation persists in every sufficiently long multiplicative block. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

lemma exp_range {x w T L y : ℝ} {D n : ℕ} (hn : 1 ≤ n)
    (hD : Real.exp (L+w) < D)
    (ht : T ∈ Set.Icc (Real.log n - x) (Real.log n - x + L))
    (hy : y ∈ Set.Ioo x (x+w)) :
    ⌊Real.exp (y+T)⌋₊ ∈ Finset.Icc n (D*n) := by
  have lo : Real.log n ≤ y+T := by linarith [ht.1,hy.1]
  have hi : y+T ≤ L+w+Real.log n := by linarith [ht.2,hy.2]
  rw [Finset.mem_Icc]
  constructor
  · exact Nat.le_floor ((Real.log_le_iff_le_exp (by positivity)).mp lo)
  have he := Real.exp_le_exp.mpr hi
  rw [Real.exp_add (L+w), Real.exp_log (by positivity)] at he
  have hu := (Nat.floor_le (Real.exp_pos _).le).trans (he.trans
    (mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg _)))
  exact_mod_cast hu

lemma thick_from_window {ι : Type} {S : Finset ι} {f : ι → ℝ → ℝ}
    {P : ℕ → Prop} {x w : ℝ} (hw : 0 < w) (hu : w ≤ 1)
    (hf : ∀ i ∈ S, Regular (f i)) {M : ℕ}
    (hp : ∀ T y : ℝ, y ∈ Set.Ioo x (x+w) → M ≤ ⌊Real.exp (y+T)⌋₊ →
      (∀ i ∈ S, |f i (y+T)-f i y| ≤ 1) → P ⌊Real.exp (y+T)⌋₊) :
    Thick P := by
  obtain ⟨L,_,hL⟩ := (joint S f hf (w/2) (by positivity)).frequent
  obtain ⟨D,hD⟩ := exists_nat_gt (Real.exp (L+w))
  have hD' : (0:ℝ) < D := (Real.exp_pos _).trans hD
  refine ⟨D,by exact_mod_cast hD',w/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with n hn hn'
  obtain ⟨T,ht,hvol⟩ := hL (Real.log n - x)
  refine cell_count (x := x) (T := T) hn' hw _ (fun m hm =>
    (Finset.mem_Icc.mp (mem_filter.mp hm).1).1) _ (hvol x) ?_
  intro y hy he
  have hr := exp_range hn' hD ht hy
  refine mem_filter.mpr ⟨hr,hp T y hy (hn.trans (Finset.mem_Icc.mp hr).1) ?_⟩
  intro i hi
  by_contra! h
  exact he (Set.mem_iUnion₂.mpr ⟨i,hi,⟨hy.1.le,by linarith [hy.2]⟩,h⟩)

lemma Thick.unbounded {P : ℕ → Prop} (h : Thick P) (B : ℕ) : ∃ m ≥ B, P m := by
  obtain ⟨D,_,c,hc,hh⟩ := h
  obtain ⟨n,hn,hu⟩ := ((eventually_ge_atTop (B+1)).and hh).exists
  have hp : 0 < (((Finset.Icc n (D*n)).filter P).card:ℝ) :=
    lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr (by omega))) hu
  obtain ⟨m,hm⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
  exact ⟨m,le_trans (by omega : B ≤ n) (Finset.mem_Icc.mp h₁).1,h₂⟩

end Steps.Slope.Race
