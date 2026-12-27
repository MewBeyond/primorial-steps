import Steps.Bridge

/-! The larger range needed when the difference does not divide the start. -/

namespace Steps

open Nat

def Wide (m : ℕ) : Prop :=
  (∃ C : ℕ, 0 < C ∧ Split32 C ∧
    (4 ^ 92 * C ^ 2 ≤ m ^ 19 ∨ (2 ^ 192 ≤ m ∧ 4 ^ 92 * C ^ 2 ≤ m ^ 45))) ∨
  (∃ K : ℕ, 0 < K ∧ IntegerABC K ∧ 2 ^ 192 ≤ m ∧ 4 ^ 29 * Diff.cost K ^ 2 ≤ m ^ 3)

theorem wide_height {m a b S : ℕ} (hm : 2 ^ 33 ≤ m) (hl : Wide m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ 16 ^ m) (hs : Covers m a b S) :
    top m a b ≤ m ^ 2 := by
  have hc (hp : 2 ^ 192 ≤ m) (ht : top m a b ≤ m ^ 3) : top m a b ≤ m ^ 2 :=
    logarithmic_cap (L := 1) (by decide) hp ha hb hab hS hw hs (by simpa using ht)
  rcases hl with ⟨C, _, hf, hC⟩ | ⟨K, hk, hf, hp, hK⟩
  · have h : top m a b ^ 26 ≤ m ^ 33 * (4 ^ 92 * C ^ 2) :=
      global_height_cost (v := 2) (e := 26) hf (by decide) (by decide) (by omega)
        (by norm_num; omega) ha hb hab hS hw hs
    rcases hC with hC | hC
    · apply (Nat.pow_le_pow_iff_left (by decide : 26 ≠ 0)).mp
      refine h.trans ((Nat.mul_le_mul_left _ hC).trans ?_)
      rw [← pow_add, ← pow_mul]
    apply hc hC.1
    apply (Nat.pow_le_pow_iff_left (by decide : 26 ≠ 0)).mp
    refine h.trans ((Nat.mul_le_mul_left _ hC.2).trans ?_)
    rw [← pow_add, ← pow_mul]
  · have h : top m a b ^ 5 ≤ m ^ 12 * (4 ^ 29 * Diff.cost K ^ 2) :=
      global_height_cost (v := 2) (e := 5) (Diff.marked11 hk hf) (by decide) (by decide)
        (by omega) (by norm_num; omega) ha hb hab hS hw hs
    apply hc hp
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    refine h.trans ((Nat.mul_le_mul_left _ hK).trans ?_)
    rw [← pow_add, ← pow_mul]

theorem eventual_wide (h : (∃ C : ℕ, 0 < C ∧ Split32 C) ∨
    (∃ K : ℕ, 0 < K ∧ IntegerABC K)) :
    ∃ L : ℕ, ∀ m ≥ L, 2 ^ 33 ≤ m ∧ Wide m := by
  rcases h with ⟨C, hc, hf⟩ | ⟨K, hk, hf⟩
  · refine ⟨max (2 ^ 33) (4 ^ 92 * C ^ 2), fun m hm =>
      ⟨(le_max_left _ _).trans hm, Or.inl ⟨C, hc, hf, Or.inl ?_⟩⟩⟩
    refine ((le_max_right _ _).trans hm).trans ?_
    simpa using Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 19)
  · refine ⟨max (2 ^ 192) (4 ^ 29 * Diff.cost K ^ 2), fun m hm =>
      ⟨by omega, Or.inr ⟨K, hk, hf, (le_max_left _ _).trans hm, ?_⟩⟩⟩
    refine ((le_max_right _ _).trans hm).trans ?_
    simpa using Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 3)

end Steps
