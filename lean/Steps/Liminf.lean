import Steps.RealIndex

/-! Real lower limits for all three statistics, in the same notation as the statements. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical
open Filter

lemma difference_stat {m : ℕ} (hm : 2 ≤ m) : Statistic m difference :=
  fun N d _ hd => ⟨hd,d_le hm N d⟩

lemma start_stat (m : ℕ) : Statistic m start :=
  fun N d hn _ => ⟨hn,n_le m N d⟩

lemma common_stat (m : ℕ) : Statistic m Nat.gcd :=
  fun N d hn _ => ⟨Nat.gcd_pos_of_pos_left d hn,(Nat.gcd_le_left d hn).trans (n_le m N d)⟩

lemma width_pos (m : ℕ) {k : ℕ} (hk : 2 ≤ k) : 0 < width m k :=
  lt_of_lt_of_le (pow_pos (by omega : 0 < k) 2) (le_max_right ..)

lemma finish_pos (n : ℕ) {k : ℕ} (hk : 2 ≤ k) : 0 < finish n k := by unfold finish;omega

theorem lower_indices {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (h : Pack.IntegerFamily) :
    (num m k:ℝ)/width m k ≤ index m k difference ∧
    (rev m k:ℝ)/finish (rev m k) k ≤ index m k start ∧
    (common m k:ℝ)/finish (common m k) k ≤ index m k Nat.gcd := by
  obtain ⟨h₁,h₂,h₃⟩ := three_lower hm hk h
  exact ⟨h₁.real hm (difference_stat hm) (width_pos m hk),
    h₂.real hm (start_stat m) (finish_pos _ hk),h₃.real hm (common_stat m) (finish_pos _ hk)⟩

theorem upper_par {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hc : m = 2 ∨ Matched k) :
    index m k difference ≤ (num m k:ℝ)/width m k ∧
    index m k start ≤ (rev m k:ℝ)/finish (rev m k) k :=
  ⟨(difference_attained hm hk hc).approaches.real hm (difference_stat hm) (width_pos m hk),
   (start_attained hm hk hc).approaches.real hm (start_stat m) (finish_pos _ hk)⟩

theorem upper_common {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hc : m = 2 ∨ CommonOrder k) :
    index m k Nat.gcd ≤ (common m k:ℝ)/finish (common m k) k :=
  (gcd_upper hm hk hc).real hm (common_stat m) (finish_pos _ hk)

theorem real_indices {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (h : Pack.IntegerFamily) :
    ((m = 2 ∨ Matched k) →
      index m k difference = (num m k:ℝ)/width m k ∧
      index m k start = (rev m k:ℝ)/finish (rev m k) k) ∧
    ((m = 2 ∨ CommonOrder k) →
      index m k Nat.gcd = (common m k:ℝ)/finish (common m k) k) := by
  obtain ⟨h₁,h₂,h₃⟩ := lower_indices hm hk h
  exact ⟨fun hc => ⟨le_antisymm (upper_par hm hk hc).1 h₁,
    le_antisymm (upper_par hm hk hc).2 h₂⟩,
    fun hc => le_antisymm (upper_common hm hk hc) h₃⟩

end Steps.Spacing
