import Steps.BoxTight
import Steps.BoxAffine

/-! Use the two extreme abscissae to control every point in the window. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma line_count {X Z : ℕ} (hc : a.Coprime b)
    (hu : Set.InjOn x (S : Set ℕ)) (h : Points m N a b S t x)
    (g : Tier m N P S t x) (hw : Inside S x X Z)
    (ht : Tight m N P a b Z) (hb : Z^3 < b) :
    S.card ≤ 3^b.primeFactors.card := by
  rcases S.eq_empty_or_nonempty with he|hs
  · simp [he]
  obtain ⟨i,hi,hmin⟩ := exists_min_image S x hs
  obtain ⟨k,hk,hmax⟩ := exists_max_image S x hs
  by_cases h₀ : x k = x i
  · refine (card_le_one.mpr (fun j hj l hl => hu hj hl ?_)).trans (Nat.pow_pos (by decide))
    exact le_antisymm ((hmax j hj).trans (h₀.trans_le (hmin l hl)))
      ((hmax l hl).trans (h₀.trans_le (hmin j hj)))
  refine affine_count (D:=(x k:ℤ)-x i) (A:=(x k:ℤ)*t i-x i*t k)
    (C:=(t k:ℤ)-t i) (by omega) hc (by omega) hu
    (fun j hj => (h _ hj).2.2.2) ?_ ?_
  · intro j hj
    have hy := (Nat.add_sub_of_le (hmin j hj)).symm
    have hz := (Nat.add_sub_of_le (hmax j hj)).symm
    exact line_equation hy hz (triple h g hw ht hi hj hk hy hz).1
  intro j hj l hl
  have h₁ := hw _ hj
  have h₂ := hw _ hl
  exact (Nat.pow_le_pow_left (by omega) _).trans_lt hb

lemma two_ends {X Z K : ℕ} (hu : Set.InjOn x (S : Set ℕ))
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hw : Inside S x X Z) (ht : Tight m N P a b Z)
    (hK : 2*b*N^3 < K^2) : S.card ≤ 2*K := by
  rcases S.eq_empty_or_nonempty with he|hs
  · simp [he]
  obtain ⟨i,hi,hmin⟩ := exists_min_image S x hs
  obtain ⟨k,hk,hmax⟩ := exists_max_image S x hs
  let test := fun j => x j-x i < K
  have hpos : 0 < K := by
    by_contra! he
    simp [show K = 0 by omega] at hK
  have hleft : (S.filter test).card ≤ K := by
    refine le_trans ?_ (card_range K).le
    refine card_le_card_of_injOn (fun j => x j-x i)
      (fun j hj => mem_range.mpr (mem_filter.mp hj).2) ?_
    intro j hj l hl he
    have hj' := (mem_filter.mp hj).1
    have hl' := (mem_filter.mp hl).1
    have := hmin j hj'
    have := hmin l hl'
    dsimp at he
    exact hu hj' hl' (by omega)
  have hright : (S.filter (fun j => ¬test j)).card ≤ K := by
    refine le_trans ?_ (card_range K).le
    refine card_le_card_of_injOn (fun j => x k-x j) ?_ ?_
    · intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      have h₁ := le_of_not_gt hp
      have hy := (Nat.add_sub_of_le (hmin j hj)).symm
      have hz := (Nat.add_sub_of_le (hmax j hj)).symm
      have hv := (triple h g hw ht hi hj hk hy hz).2 (hpos.trans_le h₁)
      exact mem_range.mpr (lt_of_not_ge (fun h₂ =>
        hK.not_ge (by rw [pow_two];exact (Nat.mul_le_mul h₁ h₂).trans hv)))
    intro j hj l hl he
    have hj' := (mem_filter.mp hj).1
    have hl' := (mem_filter.mp hl).1
    have := hmax j hj'
    have := hmax l hl'
    dsimp at he
    exact hu hj' hl' (by omega)
  have := filter_card_add_filter_neg_card_eq_card (s:=S) test
  omega


end

end Steps.Box
