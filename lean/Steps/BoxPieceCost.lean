import Steps.BoxBins

/-! The fourth power of B pays for both small-step tests. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b U V W X Z K z i j : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 1024

lemma piece_length (s : Scale m N B) (hl : P ≤ B) :
    bins P N*N*N^2 ≤ m := by
  calc
    _ = N^7*P := by unfold bins;ring
    _ ≤ N^7*B := Nat.mul_le_mul_left _ hl
    _ ≤ m := by simpa only [pow_one] using (s.limit (u:=7) (v:=1) (by decide) (by decide)).le

lemma piece_tight (s : Scale m N B) (hh : Height m N B a b)
    (hl : P ≤ B) (hd : b ≤ (P*N^2)^3) :
    Tight m N P a b (P*(bins P N*N)*N) := by
  have hn : 32 ≤ N := le_trans (by decide) s.big
  refine tight_of s hh (piece_length s hl) ?_ ?_
  · calc
      _ ≤ N*B^2*(bins P N*N)^3*N^7 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      _ = N^23*B^2*P^2*P := by unfold bins;ring
      _ ≤ N^23*B^2*B^2*P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hl _))
      _ = N^23*B^4*P := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (s.limit (by decide) le_rfl).le
  · calc
      _ ≤ N*(P*N^2)^3*(bins P N*N)*N^3 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hd))
      _ = N^15*P^3*P := by unfold bins;ring
      _ ≤ N^15*B^3*P := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
      _ ≤ _ := Nat.mul_le_mul_right _ (s.limit (by decide) (by decide)).le

lemma fifth_tight (s : Scale m N B) (hh : Height m N B a b) (hp : 0 < P)
    (hl : P ≤ B) (hd : b ≤ (P*N^2)^5 ∨ b ≤ B^2) :
    Tight m N P a b (P*N^2) := by
  have hn : 32 ≤ N := le_trans (by decide) s.big
  rw [pow_two,← mul_assoc]
  refine tight_of s hh ?_ ?_ ?_
  · rw [← pow_succ']
    exact (Nat.pow_le_pow_right s.start (by decide : 3 ≤ 500)).trans s.2.2.1
  · calc
      _ ≤ N*B^2*N^3*N^7 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      _ = N^11*B^2 := by ring
      _ ≤ m*P := (s.limit (by decide) (by decide)).le.trans (Nat.le_mul_of_pos_right _ hp)
  rcases hd with hd|hd
  · calc
      _ ≤ N*(P*N^2)^5*N*N^3 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hd))
      _ = N^15*P^4*P := by ring
      _ ≤ N^15*B^4*P := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
      _ ≤ _ := Nat.mul_le_mul_right _ (s.limit (by decide) le_rfl).le
  calc
    _ ≤ N*B^2*N*N^3 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hd))
    _ = N^5*B^2 := by ring
    _ ≤ _ := (s.limit (by decide) (by decide)).le.trans (Nat.le_mul_of_pos_right _ hp)


end

end Steps.Box
