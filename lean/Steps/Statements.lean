import Steps.SecondMinimum
import Steps.Finite
import Steps.Higher
import Steps.Upstream

/-! Joint conclusions with the disjunction of height ranges written out. -/

namespace Steps

open Nat

/-- The three extensions of the first window, in the form used in the paper. -/
theorem extended_runs {m k N d q : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k)
    (hn : 0 < N) (hd : 0 < d) (hw : d ≤ window m ^ k) (hq : Missing d q)
    (h : (2 ^ 60 ≤ m ∧ DivisorCap m N d) ∨
      (∃ L : ℕ, 0 < L ∧ 2 ^ (192 * L) ≤ m ∧ CubicCap L m N d) ∨
      (∃ r : ℕ, 2 ≤ r ∧ r ≤ k ∧ 4 ^ (4 * r) ≤ m ∧
        top m (N / N.gcd d) (d / N.gcd d) ≤ m ^ r)) :
    Progression k m N d ↔ Full k d ∧ ∃ u : ℕ, 0 < u ∧ N = u * d ∧ u + m ≤ q := by
  refine Iff.trans ?_ (normal_iff hk hm hw hq)
  rcases h with ⟨hl, ht⟩ | ⟨L, hL, hl, ht⟩ | ⟨r, hr, hr', hl, ht⟩
  · exact divisor_band hk hl hn hd hw ht
  · exact logarithmic_band hk hL hl hn hd hw ht
  · exact order_band hr hr' hl hn hd hw ht

theorem second_equality {m k N q : ℕ} (hm : 2 ^ 33 ≤ m) (hk : 2 ≤ k)
    (hp : PrimeTest m) (hq : Next (2 * m) q) (hn : 0 < N) :
    (Progression k m N (oddScale m k * 2) ∧ ¬oddScale m k * 2 ∣ N ∧
      RangeAt m N (oddScale m k * 2)) ↔
    ∃ a : ℕ, 0 < a ∧ a ≤ m ∧ a.Coprime 2 ∧ N = oddScale m k * a ∧ top m a 2 < q := by
  have hg : 0 < oddScale m k := Nat.pow_pos (half_pos (by omega))
  exact (second_band hk hm hp hn (Nat.mul_pos hg (by decide)) (second_in_window _ _)).trans
    (second_starts (by omega) hk hq)

theorem two_minima (he : ThirdEstimate) {m k : ℕ} (hm : 2 ^ 33 ≤ m) (hk : 2 ≤ k) :
    IsLeast {d : ℕ | LowFits k m d} (primorial m ^ k) ∧
    IsLeast {d : ℕ | LowNondiv k m d} (oddScale m k * 2) :=
  ⟨low_minimum hk (by omega), second_minimum_low hk hm (prime_test he hm)⟩

lemma Wide.long {m : ℕ} (hm : 2 ^ 33 ≤ m) (hl : Wide m) : Long m := by
  refine ⟨by omega, ?_⟩
  rcases hl with ⟨C, hc, hf, h⟩ | ⟨K, hk, hf, hp, h⟩
  · refine Or.inl ⟨C, hc, hf, ?_⟩
    have hu := Nat.mul_le_mul_right (C ^ 2)
      (Nat.pow_le_pow_right (by decide : 0 < 4) (by decide : 59 ≤ 92))
    exact h.imp (fun h => hu.trans h) (fun h => ⟨h.1, hu.trans h.2⟩)
  · have hu := Nat.mul_le_mul_right (Diff.cost K ^ 2)
      (Nat.pow_le_pow_right (by decide : 0 < 4) (by decide : 17 ≤ 29))
    exact Or.inr ⟨K, hk, hf, hp, hu.trans h⟩

theorem two_minima_all (he : ThirdEstimate) {m k : ℕ} (hm : 2 ^ 33 ≤ m)
    (hk : 2 ≤ k) (hl : Wide m) :
    IsLeast {d : ℕ | Fits k m d} (primorial m ^ k) ∧
    IsLeast {d : ℕ | Nondiv k m d} (oddScale m k * 2) :=
  ⟨minimum hk (hl.long hm), second_minimum hk hm (prime_test he hm) hl⟩

theorem eventual_two (he : ThirdEstimate) (h : (∃ C : ℕ, 0 < C ∧ Split32 C) ∨
    (∃ K : ℕ, 0 < K ∧ IntegerABC K)) :
    ∃ L : ℕ, ∀ m ≥ L, ∀ k ≥ 2,
      IsLeast {d : ℕ | Fits k m d} (primorial m ^ k) ∧
      IsLeast {d : ℕ | Nondiv k m d} ((primorial (2 * m) / 2) ^ k * 2) := by
  obtain ⟨L, hL⟩ := eventual_wide h
  exact ⟨L, fun m hm _ hk => two_minima_all he (hL m hm).1 hk (hL m hm).2⟩

end Steps
