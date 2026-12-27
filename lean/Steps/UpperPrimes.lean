import Steps.RateReduction
import Steps.Runs

/-! Uniform rational certificates for the upper half of the harmonic sum. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

def Enough (b : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p < b ∧ b < 2*p) ∧ b^2 < ∏ p ∈ s,p

lemma enough_three {b : ℕ} (p q r : ℕ)
    (hh : p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ (2*p)^2 < p*q*r)
    (hb : r < b ∧ b < 2*p) : Enough b := by
  obtain ⟨hp,hq,hr,h₁,h₂,hi⟩ := hh
  refine ⟨{p,q,r},?_,?_⟩
  · intro i h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨hp,by omega,by omega⟩
    · exact ⟨hq,by omega,by omega⟩
    exact ⟨hr,by omega,by omega⟩
  have h₃ := h₁.trans h₂
  rw [prod_insert (by simp [h₁.ne,h₃.ne]),prod_insert (by simp [h₂.ne]),prod_singleton,
    ← mul_assoc]
  exact (Nat.pow_le_pow_left hb.2.le _).trans_lt hi

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
lemma enough_cover {b : ℕ} (hb : 18 ≤ b) (h : b < 4096) : Enough b := by
  by_cases h0 : b ≤ 21
  · exact enough_three 11 13 17 (by decide +kernel) (by omega)
  by_cases h1 : b ≤ 25
  · exact enough_three 13 17 19 (by decide +kernel) (by omega)
  by_cases h2 : b ≤ 33
  · exact enough_three 17 19 23 (by decide +kernel) (by omega)
  by_cases h3 : b ≤ 45
  · exact enough_three 23 29 31 (by decide +kernel) (by omega)
  by_cases h4 : b ≤ 73
  · exact enough_three 37 41 43 (by decide +kernel) (by omega)
  by_cases h5 : b ≤ 133
  · exact enough_three 67 71 73 (by decide +kernel) (by omega)
  by_cases h6 : b ≤ 225
  · exact enough_three 113 127 131 (by decide +kernel) (by omega)
  by_cases h7 : b ≤ 397
  · exact enough_three 199 211 223 (by decide +kernel) (by omega)
  by_cases h8 : b ≤ 765
  · exact enough_three 383 389 397 (by decide +kernel) (by omega)
  by_cases h9 : b ≤ 1501
  · exact enough_three 751 757 761 (by decide +kernel) (by omega)
  by_cases h10 : b ≤ 2977
  · exact enough_three 1489 1493 1499 (by decide +kernel) (by omega)
  exact enough_three 2963 2969 2971 (by decide +kernel) (by omega)

lemma half_exp (n : ℕ) (hn : 32 ≤ n) : (128*(n+1))^2 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ 2]
    nlinarith only [ih,h,Nat.mul_le_mul_right n h]

lemma enough_all {b : ℕ} (h : 18 ≤ b) : Enough b := by
  by_cases hb : b < 4096
  · exact enough_cover h hb
  let m := b/2
  have hm : 2048 ≤ m := by unfold m;omega
  have he : b^2 ≤ 2^(m/64) := by
    apply le_trans _ (half_exp _ (by omega : 32 ≤ m/64))
    exact Nat.pow_le_pow_left (by unfold m;omega) _
  let s := through (2*m) \ through m
  have hi : through m ⊆ through (2*m) := by
    intro p hp
    obtain ⟨hl,ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hl;omega), ht⟩
  have ht : primorial m * (∏ p ∈ s,p) = primorial (2*m) := by
    rw [mul_comm]
    exact prod_sdiff hi
  refine ⟨s,?_,?_⟩
  · intro p hp
    obtain ⟨hg,hu⟩ := mem_sdiff.mp hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hg
    have hv : m < p := by
      by_contra! hh
      exact hu (mem_filter.mpr ⟨mem_range.mpr (by omega),h₂⟩)
    have := mem_range.mp h₁
    have := h₂.eq_two_or_odd
    unfold m at *
    exact ⟨h₂,by omega,by omega⟩
  apply lt_of_le_of_lt he
  apply Nat.lt_of_mul_lt_mul_left
  rw [ht]
  exact doubled_primorial (by omega : 4 ≤ m)

end Steps.Slope
