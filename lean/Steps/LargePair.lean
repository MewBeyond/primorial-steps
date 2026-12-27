import Steps.SpacingUpper

/-! An endpoint bound for individual power divisors of neighbors and a
    lossless transfer to the critical spacing problem. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def LargePair (k : ℕ) : Prop :=
  ∀ B : ℕ, 0 < B → ∃ x a b : ℕ, B ≤ x ∧ a^k ∣ x ∧ b^k ∣ x+1 ∧
    B*x ≤ (a*b)^(k-1)

lemma critical_bound {k B x a b c d : ℕ} (hk : 2 ≤ k) (hB : 0 < B)
    (hx : 0 < x) (he : x = a^k*c) (hf : x+1 = b^k*d)
    (hg : (B*2^(k-1))*x ≤ (a*b)^(k-1)) :
    B*(c*d)^(k-1) ≤ x^(k-2) := by
  have heq : (a*b)^k*(c*d) = x*(x+1) := by
    rw [mul_pow,show a^k*b^k*(c*d) = a^k*c*(b^k*d) by ring,← he,← hf]
  have ht : B*2^(k-1)*x^k ≤ ((a*b)^k)^(k-1) := by
    rw [pow_right_comm (a*b) k]
    apply le_trans _ (Nat.pow_le_pow_left hg k)
    rw [mul_pow (B*2^(k-1))]
    apply Nat.mul_le_mul_right
    exact (pow_one _).ge.trans (Nat.pow_le_pow_right (by positivity) (by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(k-1)*x^k by positivity)
  calc
    _ = B*2^(k-1)*x^k*(c*d)^(k-1) := by ring
    _ ≤ ((a*b)^k)^(k-1)*(c*d)^(k-1) := Nat.mul_le_mul_right _ ht
    _ = (x*(x+1))^(k-1) := by rw [← mul_pow,heq]
    _ ≤ (2*x^2)^(k-1) := Nat.pow_le_pow_left (by nlinarith) _
    _ = _ := by rw [mul_pow,← pow_mul,mul_assoc (2^(k-1)),← pow_add,
        show 2*(k-1) = k+(k-2) by omega]

theorem LargePair.toBuild {k : ℕ} (h : LargePair k) (hk : 2 ≤ k) :
    Build 2 k 1 := by
  intro B hB
  obtain ⟨x,a,b,hx,⟨c,he⟩,⟨d,hf⟩,hg⟩ := h (B*2^(k-1)) (by positivity)
  have hv : B ≤ x := (Nat.le_mul_of_pos_right B (by positivity)).trans hx
  have hp : 0 < x := by omega
  have ha : 0 < a := Nat.pos_of_ne_zero fun hh => by
    rw [hh,zero_pow (by omega : k ≠ 0),zero_mul] at he;omega
  have hb : 0 < b := Nat.pos_of_ne_zero fun hh => by
    rw [hh,zero_pow (by omega : k ≠ 0),zero_mul] at hf;omega
  have hc : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < a^k*c)
  have hd : 0 < d := Nat.pos_of_mul_pos_left (by omega : 0 < b^k*d)
  refine ⟨x,c*d,hv,by positivity,?_,?_⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [zero_mul,add_zero,he,show (c*d)^k*(a^k*c) = c^(k+1)*(a*d)^k by
        rw [pow_succ,mul_pow,mul_pow];ring]
      exact full_mul (full_pow_more hc (by omega)) (full_power (by positivity))
    rw [one_mul,hf,show (c*d)^k*(b^k*d) = d^(k+1)*(b*c)^k by
      rw [pow_succ,mul_pow,mul_pow];ring]
    exact full_mul (full_pow_more hd (by omega)) (full_power (by positivity))
  rw [show powerIndex 2 k = k-2 by simp [powerIndex]]
  exact critical_bound hk hB hp he hf hg

end Steps.Spacing
