import Steps.BoxEval

/-! Each signed divisor contributes at most the degree of the denominator. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {u : ι → ℤ} {S : Finset ι} {q : ℕ → ℤ} {n : ℕ}

lemma level_card (hu : Set.InjOn u (S : Set ι)) (hv : q n ≠ 0) {c : ℤ}
    (hc : n = 0 → c = 0)
    (h : ∀ i ∈ S, valAt (n+1) q (u i) = c) : S.card ≤ n := by
  induction n generalizing q S c with
  | zero =>
    have he : S = ∅ := by
      refine eq_empty_of_forall_notMem (fun i hi => hv ?_)
      simpa only [zero_add,val_one,hc rfl] using h i hi
    simp [he]
  | succ n ih =>
    by_cases he : S = ∅
    · simp [he]
    obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨g,hg,hg'⟩ := quotient_shift n q (u w)
    have ht : Set.InjOn u (↑(S.erase w)) := hu.mono (by
      intro i hi
      exact (mem_erase.mp hi).2)
    have ha (i) (hi : i ∈ S.erase w) : valAt (n+1) g (u i) = 0 := by
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have hn : u i-u w ≠ 0 := sub_ne_zero.mpr (fun e => hne (hu hi hw e))
      exact (mul_eq_zero.mp ((hg' (u i)).trans (by rw [h i hi,h w hw,sub_self]))).resolve_left hn
    have hp := card_erase_add_one hw
    have hv' : g n ≠ 0 := by rwa [hg]
    have hh := ih ht hv' (fun _ => rfl) ha
    omega


end

end Steps.Box
