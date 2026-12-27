import Steps.BoxTightCost

/-! Choice of the window length when the modulus can be smaller than a cubic in the width. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

def grain (N b : ℕ) := (b.sqrt+1)*N^2

lemma grain_pos (hn : 0 < N) (b : ℕ) : 0 < grain N b :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hn)

lemma grain_low (s : Scale m N B) (b : ℕ) : 2*b*N^3 < (grain N b)^2 := by
  have hn : 2 ≤ N := le_trans (by decide) s.ten
  have hx : b < (b.sqrt+1)^2 := by rw [pow_two];exact Nat.lt_succ_sqrt b
  calc
    _ ≤ N*b*N^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
    _ = b*N^4 := by ring
    _ < (b.sqrt+1)^2*N^4 := Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos s.start)
    _ = _ := by unfold grain;ring

lemma grain_high (s : Scale m N B) (hb : 0 < b) (hd : b ≤ (P*N^2)^3) :
    (grain N b)^2 ≤ N^11*P^3 := by
  have hs : 1 ≤ b.sqrt := Nat.le_sqrt.mpr (by omega)
  have hx : (b.sqrt+1)^2 ≤ 4*b := by
    calc
      _ ≤ (2*b.sqrt)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 4*(b.sqrt*b.sqrt) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le b)
  calc
    _ = (b.sqrt+1)^2*N^4 := by unfold grain;ring
    _ ≤ 4*b*N^4 := Nat.mul_le_mul_right _ hx
    _ ≤ N*(P*N^2)^3*N^4 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (le_trans (by decide) s.ten) hd)
    _ = _ := by ring

lemma grain_length (s : Scale m N B) (hs : Margin m N B) (hl : P ≤ B)
    (hb : 0 < b) (hd : b ≤ (P*N^2)^3) : grain N b*N^2 ≤ m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  calc
    _ ≤ N^11*B^3*(N^2)^2 := Nat.mul_le_mul_right _
      ((grain_high s hb hd).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)))
    _ = N^15*B^3 := by ring
    _ ≤ _ := (s.save hs (by decide) (by decide)).le


end

end Steps.Box
