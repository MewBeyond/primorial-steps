import Steps.BoxSize

/-! Recover a numerator of degree at most three and a denominator with prescribed leading term. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {M : ℤ} {j : ℕ}

def Relation (S : Finset ι) (u y : ι → ℤ) (j : ℕ) (p q : ℕ → ℤ) :=
  ∀ i ∈ S, valAt 4 p (u i) + y i * valAt (j+1) q (u i) = 0

def Small (M : ℤ) (q : ℕ → ℤ) := ∀ k, |q k| ≤ M^70

lemma recover (h : Fits S u y M) (hj : j ≤ 5) (hf : Flat (4+(j+1)) S u y)
    {a : Fin (4+j) → ι} (ha : ∀ i, a i ∈ S) :
    ∃ p q, Relation S u y j p q ∧ Small M q ∧ q j = (table u y a).det := by
  let z := a ⟨0,by omega⟩
  have hz : z ∈ S := ha _
  let A := table u y (extend a z)
  let w (k : ℕ) := if hk : k < 4+j+1 then A.adjugate ⟨k,hk⟩ (Fin.last (4+j)) else 0
  let q (k : ℕ) := w (4+k)
  refine ⟨w,q,?_,?_,?_⟩
  · intro i hi
    rw [← entry_sum,← hf (extend a i) (extend_mem ha hi),← expansion _ _ _ z]
    refine sum_congr rfl (fun k _ => ?_)
    have he : terms w q k.val = w k.val := by
      rw [terms]
      split_ifs with hk
      · rfl
      exact congrArg w (by omega : 4 + (k.val-4) = k.val)
    rw [he]
    unfold w
    rw [dif_pos (by omega)]
    rfl
  · intro k
    unfold q w
    split_ifs
    · exact cofactor_size h (by omega) (extend_mem ha hz) _ _
    rw [abs_zero]
    exact pow_nonneg (by linarith [h.1]) _
  · unfold q w
    rw [dif_pos (by omega)]
    exact last_minor u y a z


end

end Steps.Box
