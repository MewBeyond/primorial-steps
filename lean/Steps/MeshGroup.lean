import Steps.MeshEnergy
import Steps.Moment

/-! Grouping nonnegative terms along any increasing cofinal sequence of cut points. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


def sectionSum (v : ℕ → ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.Ico (v j) (v (j+1)), f i

variable {v : ℕ → ℕ} {f : ℕ → ℝ}

lemma sections_add (hv : Monotone v) (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (v 0), f i) + (∑ j ∈ range n, sectionSum v f j) =
      ∑ i ∈ range (v n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← add_assoc,ih,sectionSum,sum_range_add_sum_Ico f
      (hv (Nat.le_succ n))]

lemma sections_nn (v : ℕ → ℕ) (hf : ∀ i, 0 ≤ f i) (j : ℕ) :
    0 ≤ sectionSum v f j := sum_nonneg fun i _ => hf i

lemma sections_summable (hv : Monotone v) (ht : Tendsto v atTop atTop)
    (hf : ∀ i, 0 ≤ f i) :
    Summable (sectionSum v f) ↔ Summable f := by
  constructor
  · intro hs
    refine summable_of_sum_range_le
      (c:=(∑ i ∈ range (v 0), f i) + ∑' i, sectionSum v f i) hf ?_
    intro n
    obtain ⟨m,hm⟩ := (ht.eventually (eventually_ge_atTop n)).exists
    refine (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ _ => hf i)).trans ?_
    rw [← sections_add hv f m]
    exact add_le_add le_rfl (hs.sum_le_tsum _ (fun i _ => sections_nn v hf i))
  · intro hs
    refine summable_of_sum_range_le (c:=∑' i, f i) (sections_nn v hf) ?_
    intro n
    refine (le_add_of_nonneg_left
      (sum_nonneg (s:=range (v 0)) (fun i _ => hf i))).trans ?_
    rw [sections_add hv]
    exact hs.sum_le_tsum _ fun i _ => hf i

lemma dyadic_summable (hf : ∀ i, 0 ≤ f i) :
    Summable (fun j : ℕ => ∑ i ∈ blocks (2^j), f i) ↔ Summable f := by
  have hm : Monotone (fun n : ℕ => (2:ℕ)^n) :=
    monotone_nat_of_le_succ (fun i => by rw [pow_succ]; omega)
  have ht : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hh : sectionSum (fun n : ℕ => (2:ℕ)^n) f = (fun j => ∑ i ∈ blocks (2^j), f i) := by
    funext j
    simp only [sectionSum,blocks,pow_succ']
  rw [← hh]
  exact sections_summable hm ht hf


end

end Steps.Sampling
