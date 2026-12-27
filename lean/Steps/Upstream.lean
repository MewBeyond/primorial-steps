import Steps.Starts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Conversion of the real-power formulation, with the multiplier left explicit. -/

namespace Steps

set_option exponentiation.threshold 1024

/-- The single real-power instance used here. -/
def RealABC (M : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → a.Coprime b →
    (c : ℝ) ≤ (M : ℝ) * (rad (a * b * c) : ℝ) ^ (1 + (1 : ℝ) / 511)

/-- A multiplier in the real-power convention gives exactly M^511. -/
theorem integer_of_real {M : ℕ} (h : RealABC M) : IntegerABC (M ^ 511) := by
  intro a b ha hb hab
  have ht := h a b (a + b) ha hb rfl hab
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) ht 511
  have he : (1 + (1 : ℝ) / 511) * (↑(511 : ℕ) : ℝ) = ↑(512 : ℕ) := by norm_num
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), he, Real.rpow_natCast] at hp
  apply (Nat.cast_le (α := ℝ)).mp
  rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]

theorem real_positive {M : ℕ} (h : RealABC M) : 0 < M := by
  by_contra! hn
  have h1 := h 1 1 2 (by decide) (by decide) rfl (Nat.coprime_one_left _)
  rw [show M = 0 by omega, Nat.cast_zero, zero_mul] at h1
  norm_num at h1

theorem long_of_real {M m : ℕ} (h : RealABC M) (hm : ABCSize (M ^ 511) m) : Long m :=
  long_of_abc (Nat.pow_pos (real_positive h)) (integer_of_real h) hm

theorem eventual_of_real (h : ∃ M : ℕ, RealABC M) :
    ∃ L : ℕ, ∀ m ≥ L, ∀ k ≥ 2, IsLeast {d : ℕ | Fits k m d} (primorial m ^ k) := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨L, hl⟩ := eventual_test (M ^ 511)
  exact ⟨L, fun m hm _ hk => minimum hk (long_of_real hM (hl m hm))⟩

end Steps
