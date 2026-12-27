import Steps.ABC
import Steps.LogCubic

/-! Two fixed inputs with explicit length tests. -/

namespace Steps

def SplitSize (C m : ℕ) : Prop :=
  4 ^ 59 * C ^ 2 ≤ m ^ 19 ∨ (2 ^ 192 ≤ m ∧ 4 ^ 59 * C ^ 2 ≤ m ^ 45)

def ABCSize (K m : ℕ) : Prop :=
  2 ^ 192 ≤ m ∧ 4 ^ 17 * Diff.cost K ^ 2 ≤ m ^ 3

def Long (m : ℕ) : Prop :=
  1025 ≤ m ∧ ((∃ C : ℕ, 0 < C ∧ Split32 C ∧ SplitSize C m) ∨
    (∃ K : ℕ, 0 < K ∧ IntegerABC K ∧ ABCSize K m))

lemma Long.four {m : ℕ} (h : Long m) : 4 ≤ m := le_trans (by decide) h.1

lemma Long.mono {m n : ℕ} (hm : Long m) (h : m ≤ n) : Long n := by
  refine ⟨hm.1.trans h, ?_⟩
  rcases hm.2 with ⟨C, hc, hf, ht⟩ | ⟨K, hk, hf, ht⟩
  · refine Or.inl ⟨C, hc, hf, ?_⟩
    rcases ht with ht | ht
    · exact Or.inl (ht.trans (Nat.pow_le_pow_left h _))
    · exact Or.inr ⟨ht.1.trans h, ht.2.trans (Nat.pow_le_pow_left h _)⟩
  · exact Or.inr ⟨K, hk, hf, ht.1.trans h, ht.2.trans (Nat.pow_le_pow_left h _)⟩

theorem long_of_abc {K m : ℕ} (hk : 0 < K) (hf : IntegerABC K)
    (hm : ABCSize K m) : Long m :=
  ⟨le_trans (by decide) hm.1, Or.inr ⟨K, hk, hf, hm⟩⟩

lemma eventual_test (K : ℕ) :
    ∃ L : ℕ, ∀ m ≥ L, ABCSize K m := by
  refine ⟨max (2 ^ 192) (4 ^ 17 * Diff.cost K ^ 2), ?_⟩
  intro m hm
  refine ⟨(le_max_left _ _).trans hm, ((le_max_right _ _).trans hm).trans ?_⟩
  simpa using Nat.pow_le_pow_right (show 0 < m by omega) (by decide : 1 ≤ 3)

theorem abc_height {K m a b S : ℕ} (hk : 0 < K) (hf : IntegerABC K)
    (hm : ABCSize K m) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ window m) (hs : Covers m a b S) :
    top m a b ≤ m ^ 3 := by
  have hl := hm.1
  have hc : top m a b ^ 5 ≤ m ^ 12 * (4 ^ 17 * Diff.cost K ^ 2) :=
    height_cost (e := 5) (Diff.marked11 hk hf) (by decide) (by decide) (by omega)
      (by norm_num; omega) ha hb hab hS hw hs
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  refine hc.trans ((Nat.mul_le_mul_left _ hm.2).trans ?_)
  rw [← pow_add, ← pow_mul]

theorem split_height {C m a b S : ℕ} (hf : Split32 C)
    (hm : 1025 ≤ m) (hC : 4 ^ 59 * C ^ 2 ≤ m ^ 45)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ window m) (hs : Covers m a b S) :
    top m a b ≤ m ^ 3 := by
  have hc : top m a b ^ 26 ≤ m ^ 33 * (4 ^ 59 * C ^ 2) :=
    height_cost (e := 26) hf (by decide) (by decide) (by omega) hm ha hb hab hS hw hs
  apply (Nat.pow_le_pow_iff_left (by decide : 26 ≠ 0)).mp
  refine hc.trans ((Nat.mul_le_mul_left _ hC).trans ?_)
  rw [← pow_add, ← pow_mul]

theorem rigidity {m a b S : ℕ} (hm : Long m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ window m) (hs : Covers m a b S) :
    b = 1 ∧ a ≤ m := by
  have hc (hl : 2 ^ 192 ≤ m) (ht : top m a b ≤ m ^ 3) : b = 1 ∧ a ≤ m :=
    logarithmic_rigidity (L := 1) (by decide) hl ha hb hab hS hw hs (by simpa using ht)
  rcases hm.2 with ⟨C, _, hf, hC⟩ | ⟨K, hk, hf, hK⟩
  · rcases hC with hC | hC
    · exact low_rigidity hm.four ha hb hab hS hw hs (height_cap hf hm.1 hC ha hb hab hS hw hs)
    · exact hc hC.1 (split_height hf hm.1 hC.2 ha hb hab hS hw hs)
  · exact hc hK.1 (abc_height hk hf hK ha hb hab hS hw hs)

end Steps
