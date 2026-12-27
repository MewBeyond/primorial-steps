import Steps.TwistGcd

/-! Exact range of the matching statements proved here. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def CommonOrder (k : ℕ) := k = 2 ∨ 3 ∣ k ∨ 4 ∣ k ∨ k%4 = 3 ∨ k%8 = 6

theorem start_attained {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hc : m = 2 ∨ Matched k) :
    Attains m k start (rev m k) (finish (rev m k) k) := by
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    exact (two_fixed hk).1
  rcases eq_or_lt_of_le hk with h'|h'
  · subst k
    exact start_square (by omega)
  exact (start_matched (by omega) (by omega) (hc.resolve_left (by omega))).attains

theorem gcd_upper {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hc : m = 2 ∨ CommonOrder k) :
    Approaches m k Nat.gcd (common m k) (finish (common m k) k) := by
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    exact (two_fixed hk).2.approaches
  rcases hc.resolve_left (by omega) with rfl|hg|hg|hg|hg
  · exact (square_gcd hm).approaches
  · exact high_gcd (by omega) (by omega) (Or.inl hg)
  · exact high_gcd (by omega) (by omega) (Or.inr hg)
  · exact Mark.odd_gcd (by omega) hg
  exact Mark.twice_odd_gcd (by omega) hg

def Exact (m k : ℕ) (f : ℕ → ℕ → ℕ) (a b : ℕ) : Prop :=
  Below m k f a b ∧ Approaches m k f a b

theorem exact_indices {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (h : Pack.RealFamily) :
    ((m = 2 ∨ Matched k) →
      Exact m k difference (num m k) (width m k) ∧ Exact m k start (rev m k) (finish (rev m k) k)) ∧
    ((m = 2 ∨ CommonOrder k) → Exact m k Nat.gcd (common m k) (finish (common m k) k)) := by
  obtain ⟨hd,hn,hg⟩ := three_lower hm hk h.integer
  exact ⟨fun hc => ⟨⟨hd,(difference_attained hm hk hc).approaches⟩,
    ⟨hn,(start_attained hm hk hc).approaches⟩⟩,fun hc => ⟨hg,gcd_upper hm hk hc⟩⟩

theorem seven (h : Pack.RealFamily) :
    Exact 3 7 Nat.gcd 28 34 :=
  (exact_indices (by decide : 2 ≤ 3) (by decide : 2 ≤ 7) h).2 (by
    right;right;right;right;left;decide)

theorem fourteen (h : Pack.RealFamily) :
    Exact 3 14 Nat.gcd 154 167 :=
  (exact_indices (by decide : 2 ≤ 3) (by decide : 2 ≤ 14) h).2 (by
    right;right;right;right;right;decide)

end Steps.Spacing
