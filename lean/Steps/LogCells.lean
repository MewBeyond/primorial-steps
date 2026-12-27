import Steps.ReturnSets

/-! Transferring a positive amount of log length to a positive number of integers. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

def Thick (P : ℕ → Prop) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, c*n ≤ (((Finset.Icc n (D*n)).filter P).card : ℝ)

lemma Thick.mono {P Q : ℕ → Prop} (hp : Thick P) (h : ∀ᶠ m : ℕ in atTop, P m → Q m) :
    Thick Q := by
  obtain ⟨D,hD,c,hc,hp⟩ := hp
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  refine ⟨D,hD,c,hc,?_⟩
  filter_upwards [hp,eventually_ge_atTop M] with n hn hm
  refine hn.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro m hu
  obtain ⟨hi,hp'⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hi,hM m (hm.trans (Finset.mem_Icc.mp hi).1) hp'⟩

def cell (T : ℝ) (m : ℕ) := Set.Ico (Real.log m-T) (Real.log ((m:ℝ)+1)-T)

lemma cell_small {m n : ℕ} (hn : 0 < n) (hm : n ≤ m) (T : ℝ) :
    volume (cell T m) ≤ ENNReal.ofReal (1/(n:ℝ)) := by
  have hp : 0 < m := hn.trans_le hm
  rw [cell,Real.volume_Ico,sub_sub_sub_cancel_right,← Real.log_div (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (Real.log_le_sub_one_of_pos (by positivity))
  have ht : ((m:ℝ)+1)/m-1 = 1/(m:ℝ) := by field_simp;ring
  rw [ht]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm)

lemma cell_member {m : ℕ} {T y : ℝ} (hm : 0 < m) (h : m = ⌊Real.exp (y+T)⌋₊) :
    y ∈ cell T m := by
  obtain rfl := h
  rw [cell,Set.mem_Ico,sub_le_iff_le_add,lt_sub_iff_add_lt,Real.log_le_iff_le_exp
    (by positivity),Real.lt_log_iff_exp_lt (by positivity)]
  exact ⟨Nat.floor_le (Real.exp_pos _).le,Nat.lt_floor_add_one _⟩

lemma cell_count {n : ℕ} {x w T : ℝ} (hn : 0 < n) (hw : 0 < w) (s : Finset ℕ)
    (hs : ∀ m ∈ s, n ≤ m) (E : Set ℝ) (he : volume E ≤ ENNReal.ofReal (w/2))
    (h : ∀ y ∈ Set.Ioo x (x+w), y ∉ E → ⌊Real.exp (y+T)⌋₊ ∈ s) :
    w/2*n ≤ (s.card:ℝ) := by
  have sub : Set.Ioo x (x+w) ⊆ E ∪ ⋃ m ∈ s, cell T m := by
    intro y hy
    by_cases he' : y ∈ E
    · exact .inl he'
    have hm := h y hy he'
    exact .inr (Set.mem_iUnion₂.mpr ⟨_,hm,cell_member (hn.trans_le (hs _ hm)) rfl⟩)
  have hV : volume (⋃ m ∈ s, cell T m) ≤ ENNReal.ofReal ((s.card:ℝ)*(1/(n:ℝ))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ s, ENNReal.ofReal (1/(n:ℝ)) :=
        sum_le_sum (fun m hm => cell_small hn (hs m hm) T)
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  have hc := (measure_mono (μ := volume) sub).trans
    ((measure_union_le _ _).trans (_root_.add_le_add he hV))
  rw [Real.volume_Ioo,add_sub_cancel_left,← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hc
  rw [← mul_div_assoc,mul_one] at hc
  exact (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp (by linarith only [hc])

end Steps.Slope.Race
