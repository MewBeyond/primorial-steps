import Steps.BoxRoots

/-! A common multiple of denominators bounds the size of the sample by a divisor count. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {u : ι → ℤ} {S : Finset ι} {q : ℕ → ℤ} {n : ℕ}

lemma two_signs (hu : Set.InjOn u (S : Set ι)) (hv : q n ≠ 0) (hn : 0 < n)
    {d : ℕ} (h : ∀ i ∈ S, (valAt (n+1) q (u i)).natAbs = d) :
    S.card ≤ 2*n := by
  let P (i : ι) := 0 ≤ valAt (n+1) q (u i)
  have count {R : Finset ι} (hs : R ⊆ S) (c : ℤ)
      (hc : ∀ i ∈ R, valAt (n+1) q (u i) = c) : R.card ≤ n :=
    level_card (hu.mono (by exact hs)) hv (fun h => (hn.ne' h).elim) hc
  rw [← filter_card_add_filter_neg_card_eq_card (s:=S) P,two_mul]
  apply Nat.add_le_add
  · refine count (filter_subset _ _) d ?_
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    rw [← h i hi,Int.natCast_natAbs,abs_of_nonneg hp]
  · refine count (filter_subset _ _) (-d) ?_
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    rw [← h i hi,Int.natCast_natAbs,abs_of_nonpos (le_of_not_ge hp),neg_neg]

lemma divisor_levels (hu : Set.InjOn u (S : Set ι)) (hv : q n ≠ 0) (hn : 0 < n)
    {D : ℤ} (hd : D ≠ 0) (h : ∀ i ∈ S, valAt (n+1) q (u i) ∣ D) :
    S.card ≤ D.natAbs.divisors.card * (2*n) := by
  let F (d : ℕ) := S.filter fun i => (valAt (n+1) q (u i)).natAbs = d
  refine (card_le_card ?_).trans
    (card_biUnion_le_card_mul D.natAbs.divisors F (2*n) ?_)
  · intro i hi
    refine mem_biUnion.mpr ⟨_,Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (h i hi),
      Int.natAbs_ne_zero.mpr hd⟩,mem_filter.mpr ⟨hi,rfl⟩⟩
  intro d _
  exact two_signs (hu.mono (by exact filter_subset _ _)) hv hn
    (d:=d) (fun _ hi => (mem_filter.mp hi).2)


end

end Steps.Box
