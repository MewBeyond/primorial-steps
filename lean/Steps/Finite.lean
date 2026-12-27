import Steps.Box

/-! A finite decision criterion. No search of the resulting box is assumed. -/

namespace Steps

open Nat Finset

set_option exponentiation.threshold 4096

/-- The two height bounds have a common finite container. -/
def InBox (K m a b : ℕ) : Prop :=
  Candidate K m a b ∧
    (top m a b ^ 508 ≤ squareBox K m ∨ top m a b ^ 1012 ≤ higherBox K m)

def lengthLimit (K : ℕ) := max (2 ^ 192) (4 ^ 17 * Diff.cost K ^ 2)
def heightLimit (K m : ℕ) := max (squareBox K m) (higherBox K m)

theorem box_bounds {K m a b : ℕ} (h : InBox K m a b) :
    m < lengthLimit K ∧ a ≤ heightLimit K m ∧ b ≤ heightLimit K m ∧
    ∀ k : ℕ, 2 ^ k ≤ top m a b → k < heightLimit K m := by
  obtain ⟨⟨hm, hn, ha, _, _, _⟩, hh⟩ := h
  have ht : 0 < top m a b := by unfold top; omega
  have hl : top m a b ≤ heightLimit K m := by
    unfold heightLimit
    rcases hh with hh | hh
    · have hu : top m a b ≤ top m a b ^ 508 := by
        simpa using Nat.pow_le_pow_right ht (by decide : 1 ≤ 508)
      exact le_max_of_le_left (hu.trans hh)
    · have hu : top m a b ≤ top m a b ^ 1012 := by
        simpa using Nat.pow_le_pow_right ht (by decide : 1 ≤ 1012)
      exact le_max_of_le_right (hu.trans hh)
  refine ⟨?_, (Nat.le_add_right _ _).trans hl, ?_,
    fun _ hk => lt_of_lt_of_le Nat.lt_two_pow_self (hk.trans hl)⟩
  · by_contra! h
    apply hn
    have h' : m ≤ m ^ 3 := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 3)
    exact ⟨(le_max_left _ _).trans h, ((le_max_right _ _).trans h).trans h'⟩
  · exact ((Nat.le_mul_of_pos_left b (by omega : 0 < m - 1)).trans
      (Nat.le_add_left _ _)).trans hl

/-- The statement about powerful numbers alone. -/
def SquareTest (K : ℕ) : Prop :=
  ∀ m a b : ℕ, Candidate K m a b → top m a b ^ 508 ≤ squareBox K m →
    primorial m ^ 2 ≤ weight 2 m a b ^ 2 * b

/-- A finite number of shapes, and a finite order test within each shape. -/
def AllTest (K : ℕ) : Prop := ∀ m a b : ℕ, InBox K m a b → OrderTest m a b

theorem finite_squarefull {K : ℕ} (hk' : 0 < K) (hf : IntegerABC K) :
    (∀ m ≥ 4, IsLeast {d : ℕ | Fits 2 m d} (primorial m ^ 2)) ↔ SquareTest K := by
  constructor
  · intro h m a b h₀ _
    obtain ⟨hm, _, ha, hb, hab, _⟩ := h₀
    exact (minimum_criterion le_rfl hm).mp (h m hm) a b ha hb hab
  intro h m hm
  apply (minimum_criterion le_rfl hm).mpr
  intro a b ha hb hab
  by_contra! he
  exact he.not_ge (h m a b (candidate_of_failure hk' hf hm ha hb hab le_rfl he)
    (quadratic_box hf hm ha hb hab he))

theorem finite_all {K : ℕ} (hk' : 0 < K) (hf : IntegerABC K) :
    (∀ m ≥ 4, ∀ k ≥ 2, IsLeast {d : ℕ | Fits k m d} (primorial m ^ k)) ↔ AllTest K := by
  constructor
  · intro h m a b h₀
    obtain ⟨hm, _, ha, hb, hab, _⟩ := h₀.1
    exact (order_test_iff ha hb).mpr (fun k hk =>
      (minimum_criterion hk hm).mp (h m hm k hk) a b ha hb hab)
  intro h m hm k hk
  apply (minimum_criterion hk hm).mpr
  intro a b ha hb hab
  by_contra! he
  have hbox : InBox K m a b := by
    refine ⟨candidate_of_failure hk' hf hm ha hb hab hk he, ?_⟩
    rcases eq_or_lt_of_le hk with hh | hh
    · subst k
      exact Or.inl (quadratic_box hf hm ha hb hab he)
    · exact Or.inr (higher_box hf hm ha hb hab hh he)
  exact he.not_ge ((order_test_iff ha hb).mp (h m a b hbox) k hk)

end Steps
