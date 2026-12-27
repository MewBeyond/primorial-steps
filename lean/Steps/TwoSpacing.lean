import Steps.TwoPowers

/-! Two terms attain the spacing exponent for every order. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma two_indices {k : ℕ} (hk : 2 ≤ k) :
    num 2 k = k*(k-2) ∧ width 2 k = k^2 := by
  have he : num 2 k = k*(k-2) := by simp [num,powerIndex]
  refine ⟨he,max_eq_right ?_⟩
  rw [den,he]
  nlinarith only [hk,congrArg (fun n => k*n) (Nat.sub_add_cancel hk),Nat.sub_le k 1]

theorem two_difference {k : ℕ} (hk : 2 ≤ k) :
    Attains 2 k difference (num 2 k) (width 2 k) := by
  obtain ⟨hu,hv⟩ := two_indices hk
  rw [hu,hv]
  refine ⟨(2^k*(k*3^(k-1)))^(k^2),by positivity,fun B hB => ?_⟩
  obtain ⟨q,e,f,hq,he,hf,h₁,h₂,h₃,h₄⟩ := nearby k B hk hB
  have ht : q^k ≤ top 2 (2^k*e) (2^k*f) := by
    change q^k ≤ 2^k*e+1*(2^k*f)
    rw [one_mul,← mul_add]
    exact h₁.trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨2^k*e,2^k*f,by positivity,by positivity,
    hq.trans ((Nat.le_self_pow (by omega) q).trans ht),?_,?_⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · simpa using h₂
    rwa [one_mul,← mul_add]
  rw [difference]
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^k) h₄) (k^2)).trans ?_
  rw [← mul_assoc,mul_pow]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.pow_le_pow_left ht _)
  rw [← pow_mul,← pow_mul,show (k-2)*k^2=k*(k*(k-2)) by ring]

theorem difference_attained {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hc : m = 2 ∨ Matched k) : Attains m k difference (num m k) (width m k) := by
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    exact two_difference hk
  rcases eq_or_lt_of_le hk with rfl|h'
  · rcases eq_or_lt_of_le (show 3 ≤ m by omega) with rfl|hg
    · exact three_difference
    exact (square_difference (by omega)).attains
  exact (matched_difference (by omega) (by omega) (hc.resolve_left (by omega))).attains

end Steps.Spacing
