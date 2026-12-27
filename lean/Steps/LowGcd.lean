import Steps.CubeSeed

/-! Exact endpoint bounds for orders two and three. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma common_eq {m k : ℕ} (h : (3 ≤ m ∧ 3 ≤ k) ∨ (4 ≤ m ∧ k = 2)) :
    common m k + k^2 = num m k := by
  rw [common]
  apply Nat.sub_add_cancel
  rcases h with ⟨hm,hk⟩|⟨hm,rfl⟩
  · rw [sq]
    exact Nat.mul_le_mul_left _ (index_large hm hk)
  unfold num powerIndex
  omega

lemma common_more {m k : ℕ} (h : (3 ≤ m ∧ 3 ≤ k) ∨ (4 ≤ m ∧ k = 2)) :
    common (m+1) k = common m k + k*(k-1) := by
  have he : powerIndex (m+1) k = powerIndex m k+(k-1) := by
    rw [powerIndex,powerIndex,show m+1-2=m-2+1 by omega,mul_add,mul_one]
    omega
  have hg : num (m+1) k = num m k + k*(k-1) := by rw [num,num,he,mul_add]
  have h₁ := common_eq h
  have h₂ := common_eq (m := m+1) (k := k) (by omega)
  omega

theorem square_gcd {m : ℕ} (hm : 2 ≤ m) :
    Attains m 2 Nat.gcd (common m 2) (finish (common m 2) 2) := by
  by_cases h : m = 2
  · subst m
    exact (two_fixed le_rfl).2
  by_cases h₁ : m = 3
  · subst m
    obtain ⟨C,hC,h⟩ := start_square (m := 3) le_rfl
    refine ⟨C,hC,fun B hB => ?_⟩
    obtain ⟨N,d,hn,hd,hl,hr,hh⟩ := h B hB
    exact ⟨N,d,hn,hd,hl,hr,(Nat.pow_le_pow_left (Nat.gcd_le_left d hn) 1).trans hh⟩
  have hx : 4 ≤ m := by omega
  clear h h₁ hm
  induction m,hx using Nat.le_induction with
  | base => exact four_seed
  | succ m hm ih =>
    rw [common_more (Or.inr ⟨hm,rfl⟩)]
    exact add_gcd_term (by omega) ih

theorem cube_gcd {m : ℕ} (hm : 2 ≤ m) :
    Attains m 3 Nat.gcd (common m 3) (finish (common m 3) 3) := by
  rcases eq_or_lt_of_le hm with rfl|h₀
  · exact (two_fixed (by decide : 2 ≤ 3)).2
  have hx : 3 ≤ m := by omega
  clear h₀ hm
  induction m,hx using Nat.le_induction with
  | base => exact three_seed
  | succ m hm ih =>
    rw [common_more (Or.inl ⟨hm,le_rfl⟩)]
    exact add_gcd_term (by omega) ih

end Steps.Spacing
