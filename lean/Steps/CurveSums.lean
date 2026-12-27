import Steps.CurveIndex

/-! Sums of exponents and powers of the modulus in the enlarged determinant. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {j i k d n l r : ℕ}

lemma by_block {R : Type} [AddCommMonoid R] (r n : ℕ) (f : ℕ → R) :
    ∑ k ∈ range (offset r n), f k =
      ∑ j ∈ range n, ∑ i ∈ range (width r j), f (offset r j+i) := by
  induction n with
  | zero => simp [offset]
  | succ n ih =>
    rw [block_end,sum_range_add,ih,sum_range_succ]

lemma raw_depth (j : ℕ) :
    ∑ i ∈ range (2*j), i/2 = j*(j-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,show 2*j+2=2*j+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      show (2*j+1)/2=j by omega,show 2*j/2=j by omega]
    (cases j <;> simp); ring

lemma block_depth (r j : ℕ) :
    ∑ i ∈ range (width r j), depth r (offset r j+i) = (r+j)*j := by
  have he : ∑ i ∈ range (width r j), depth r (offset r j+i) =
      ∑ i ∈ range (width r j), min j (i/2) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hv,hu⟩ := lookup (mem_range.mp hi)
    rw [depth,hv,hu]
  have h₁ : ∑ i ∈ range (2*j), min j (i/2) = j*(j-1) := by
    rw [← raw_depth]
    exact sum_congr rfl fun i hi => min_eq_right (by have := mem_range.mp hi;omega)
  have h₂ (i : ℕ) : min j ((2*j+i)/2) = j := min_eq_left (by omega)
  rw [he,show width r j = 2*j+(r+1) by unfold width;omega,sum_range_add,h₁]
  simp only [h₂,sum_const,card_range,smul_eq_mul]
  (cases j <;> simp); ring

lemma block_u (r j : ℕ) :
    ∑ i ∈ range (width r j), udeg r (offset r j+i) = width r j*(width r j-1)/2 := by
  refine Eq.trans (sum_congr rfl fun i hi => (lookup (mem_range.mp hi)).2) ?_
  exact Finset.sum_range_id _

lemma block_v (r j : ℕ) :
    ∑ i ∈ range (width r j), vdeg r (offset r j+i) = width r j*j := by
  refine Eq.trans (sum_congr rfl fun i hi => (lookup (mem_range.mp hi)).1) ?_
  simp

lemma totals :
    (∑ k : Fin 253, udeg 12 k.val) = 3003 ∧
    (∑ k : Fin 253, vdeg 12 k.val) = 1485 ∧
    (∑ k : Fin 253, depth 12 k.val) = 1045 := by
  change (∑ k : Fin (offset 12 11), udeg 12 k.val) = 3003 ∧
    (∑ k : Fin (offset 12 11), vdeg 12 k.val) = 1485 ∧
    (∑ k : Fin (offset 12 11), depth 12 k.val) = 1045
  rw [Fin.sum_univ_eq_sum_range (udeg 12),Fin.sum_univ_eq_sum_range (vdeg 12),
    Fin.sum_univ_eq_sum_range (depth 12),by_block,by_block,by_block]
  simp only [block_u,block_v,block_depth]
  norm_num [sum_range_succ,width]


end

end Steps.Curve
