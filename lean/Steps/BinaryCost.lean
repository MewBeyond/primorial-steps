import Steps.BinaryRows

/-! Summing over all rows before using the common multiplier. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical

variable {q : ℕ} [NeZero q]

def Separate (s : Finset ℕ) (a : Finset ℕ → ZMod q) : Prop :=
  ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, ∀ p ∈ s, p ∣ (a B-a A).val → (p ∈ A ↔ p ∈ B)

lemma binary_cost {s : Finset ℕ} {a : Finset ℕ → ZMod q}
    (hp : ∀ p ∈ s, p.Prime ∧ p ∣ q) (hs : Separate s a) :
    overlap s.powerset a ≤ 3^s.card*q := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^s.card by positivity)
  unfold overlap
  rw [mul_sum,← card_powerset,← smul_eq_mul (b := 3^s.card*q),← sum_const]
  refine sum_le_sum fun A hA => ?_
  rw [← agree_sum s A,sum_mul,card_powerset,mul_sum]
  refine sum_le_sum fun B hB => diff_product (NeZero.pos q) (Nat.gcd_dvd_left ..) hp ?_
  intro p hx hd
  exact hs A hA B hB p hx (hd.trans (Nat.gcd_dvd_right ..))

lemma sufficient {q r H m : ℕ} (hq : 0 < q) (hr : q < H*r)
    (hh : H^2*3^m < 4^m) : q*(3^m*q) < (2^m*r)^2 := by
  have he : 0 < r := Nat.pos_of_mul_pos_left (lt_trans hq hr)
  calc
    q*(3^m*q) = q^2*3^m := by ring
    _ ≤ (H*r)^2*3^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr.le 2)
    _ = (H^2*3^m)*r^2 := by ring
    _ < 4^m*r^2 := Nat.mul_lt_mul_of_pos_right hh (by positivity)
    _ = (2^m*r)^2 := by rw [mul_pow,← pow_mul,mul_comm m 2,pow_mul];rfl

end Steps.Grid
