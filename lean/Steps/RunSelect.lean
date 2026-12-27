import Steps.MeshMove
import Steps.RunControl

/-! Choosing a worst displacement transfers a pointwise statement to every nearby length. -/

namespace Steps.Slope.Race

open Filter Topology Finset Steps.Inverse Steps.Contour Steps.Sampling
open scoped Classical BigOperators

noncomputable section

def CloseTo (C γ : ℝ) (m n : ℕ) := |(n:ℝ)-m| ≤ C*(m:ℝ)^(1-γ)

def Throughout (C γ : ℝ) (P : ℕ → Prop) (m : ℕ) :=
  ∀ n : ℕ, CloseTo C γ m n → P n

variable {γ C : ℝ}

lemma worst_case (hc : 0 ≤ C) (f : ℕ → ℕ → ℝ) :
    ∃ s : ℕ → ℕ, Moves γ s ∧ ∀ m n, CloseTo C γ m n → f m n ≤ f m (s m) := by
  let T (m : ℕ) := (range (m+⌈C*(m:ℝ)^(1-γ)⌉₊+1)).filter (CloseTo C γ m)
  have mem (m n : ℕ) (h : CloseTo C γ m n) : n ∈ T m := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),h⟩
    have hh : (n:ℝ)-m ≤ ⌈C*(m:ℝ)^(1-γ)⌉₊ := (le_trans (le_abs_self _) h).trans
      (Nat.le_ceil _)
    exact_mod_cast (sub_le_iff_le_add'.mp hh)
  have ht (m : ℕ) : (T m).Nonempty :=
    ⟨m,mem m m (by rw [CloseTo,sub_self,abs_zero]; positivity)⟩
  choose s hs hw using fun m => exists_max_image (T m) (f m) (ht m)
  exact ⟨s,⟨C,hc,Eventually.of_forall fun m => (mem_filter.mp (hs m)).2⟩,
    fun m n hn => hw m n (mem m n hn)⟩

lemma uniform_variation {u : ℕ → ℝ} (hc : 0 ≤ C)
    (h : ∀ s, Moves γ s → RootControl (fun m => u m - u (s m))) :
    ∃ K : ℝ, 0 ≤ K ∧ Preserves (fun m =>
      ∀ n, CloseTo C γ m n → |u n-u m| ≤ K*Real.sqrt m) := by
  obtain ⟨s,hs,hw⟩ := worst_case (γ:=γ) hc (fun m n => ‖u m-u n‖)
  obtain ⟨K,hK,hg⟩ := h s hs
  refine ⟨K,hK,hg.weaken (Eventually.of_forall fun m hm n hn => ?_)⟩
  rw [abs_sub_comm,← Real.norm_eq_abs]
  exact (hw m n hn).trans hm


end

end Steps.Slope.Race
