import Steps.CurveMinor

/-! The first dependent column gives a single bounded relation, with zero padding. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {U V M a b X : ℤ} {j i k d n l r : ℕ}

variable {F : Frame}

lemma first_drop (h : dependent r n S u y) :
    ∃ k < n, dependent r (k+1) S u y ∧
      ∃ w : Fin k → ι, (∀ i, w i ∈ S) ∧ (raw r u y w).det ≠ 0 := by
  induction n with
  | zero =>
    have := h Fin.elim0 (fun i => Fin.elim0 i)
    simp at this
  | succ n ih =>
    by_cases hh : dependent r n S u y
    · obtain ⟨k,hk,ht⟩ := ih hh
      exact ⟨k,by omega,ht⟩
    unfold dependent at hh
    push_neg at hh
    exact ⟨n,by omega,h,hh⟩

def Certificate (F : Frame) (S : Finset ι) (u y : ι → ℤ) (M : ℤ) (c : ℕ → ℤ) :=
  (∃ k < F.size, c k ≠ 0 ∧ ∀ r > k, c r = 0) ∧ (∀ k, |c k| ≤ M^F.height) ∧
    ∀ i ∈ S, ∑ k ∈ range F.size, mon (u i) (y i) F.r k*c k = 0

theorem certify (h : Fits S u y M) (hm : (F.size:ℤ) ≤ M) (hs : S.Nonempty)
    (hf : dependent F.r F.size S u y) : ∃ c, Certificate F S u y M c := by
  have hm' := F.one M hm
  obtain ⟨z,hz⟩ := hs
  obtain ⟨n,hn,ht,w,hw,hd⟩ := first_drop hf
  let A := raw F.r u y (extend w z)
  let c (k : ℕ) := if hk : k < n+1 then A.adjugate ⟨k,hk⟩ (Fin.last n) else 0
  refine ⟨c,⟨n,hn,?_,fun r hr => dif_neg (by omega : ¬ r < n+1)⟩,?_,?_⟩
  · have he : c n = A.adjugate (Fin.last n) (Fin.last n) := by
      simp only [c,dif_pos (Nat.lt_succ_self _)]
      rfl
    rw [he]
    unfold A
    rw [raw_last]
    exact hd
  · intro k
    unfold c
    split
    · exact raw_size h hm hn (extend_mem hw hz) _ _
    rw [abs_zero]
    exact pow_nonneg (by omega) _
  intro i hi
  have he := raw_expansion (r:=F.r) u y w z i
  rw [ht _ (extend_mem hw hi)] at he
  have hu : range (n+1) ⊆ range F.size := range_subset_range.mpr hn
  rw [← sum_subset hu (fun k _ hk => by
    simp only [mem_range] at hk
    rw [show c k = 0 from dif_neg hk,mul_zero]),
    ← Fin.sum_univ_eq_sum_range]
  refine Eq.trans (sum_congr rfl fun k _ => ?_) he
  simp only [c,dif_pos k.isLt]
  rfl


end

end Steps.Curve
