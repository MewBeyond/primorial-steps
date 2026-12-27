import Steps.BoxRelation

/-! Differences at a node lower both degrees and preserve the leading coefficient of the denominator. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {p q : ℕ → ℤ} {j : ℕ}

lemma pad_diff (f : ℕ → ℤ) (z : ℤ) : ∃ g : ℕ → ℤ, ∀ x : ℤ,
    (x-z)*valAt 4 g x = valAt 4 f x-valAt 4 f z := by
  obtain ⟨g,_,h⟩ := quotient_shift 2 f z
  let w (i : ℕ) := if i = 3 then 0 else g i
  have h₀ (x : ℤ) : valAt 4 w x = valAt 3 g x := by
    rw [val_succ 3,show w 3 = 0 by simp [w],mul_zero,add_zero]
    exact sum_congr rfl fun i hi => by
      have hv := mem_range.mp hi
      rw [show w i = g i from if_neg (by omega)]
  exact ⟨w,fun x => by rw [h₀];exact h x⟩

theorem Relation.reduce (hr : Relation S u y (j+1) p q) {z : ι} (hz : z ∈ S) :
    ∃ v : Fin (4+(j+1)) → ℤ, v (Fin.last (4+j)) = q (j+1) ∧
      ∀ a : Fin (4+(j+1)) → ι, ∀ k, a k ∈ S →
        (u (a k)-u z)*((table u y a *ᵥ v) k) =
          (y z - y (a k)) * valAt (j+2) q (u z) := by
  obtain ⟨f,hf⟩ := pad_diff p (u z)
  obtain ⟨g,hg,he⟩ := quotient_shift j q (u z)
  refine ⟨fun k => terms f g k.val,?_,?_⟩
  · change terms f g (4+j) = _
    simpa [terms,not_lt_of_ge (Nat.le_add_right 4 j)] using hg
  intro a k hk
  rw [table_value,mul_add,hf, mul_left_comm (u (a k)-u z),he]
  have hi := hr _ hk
  have hj := hr _ hz
  linarith only [hi,hj]

theorem Relation.drop (hr : Relation S u y (j+1) p q)
    (hu : Set.InjOn u (S : Set ι)) (hq : q (j+1) ≠ 0)
    {z : ι} (hz : z ∈ S) (he : valAt (j+2) q (u z) = 0) :
    Flat (4+(j+1)) (S.erase z) u y := by
  obtain ⟨v,hv,hh⟩ := hr.reduce hz
  intro a ha
  refine det_kill (v:=v) ?_ _ (hv.trans_ne hq)
  intro k
  obtain ⟨hne,hk⟩ := mem_erase.mp (ha k)
  have ht : u (a k)-u z ≠ 0 := sub_ne_zero.mpr (fun e => hne (hu hk hz e))
  exact (mul_eq_zero.mp ((hh a k hk).trans (by rw [he,mul_zero]))).resolve_left ht


end

end Steps.Box
