import Steps.BoxTier

/-! Bounds on the vertical variation after splitting at the step m B². -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma spread_top (s : Scale m N B) {d : ℕ} (hb : b ≤ d) (h : m*B^2 ≤ d) :
    spread m N B P b*(m*P^2) ≤ N^5*d := by
  have hn := s.start
  refine (Nat.div_mul_le_self _ _).trans ?_
  calc
    _ = N^2*b+2*N^4*(m*B^2) := by ring
    _ ≤ N^4*d+2*N^4*d := Nat.add_le_add
      (Nat.mul_le_mul (Nat.pow_le_pow_right hn (by decide)) hb) (Nat.mul_le_mul_left _ h)
    _ = 3*N^4*d := by ring
    _ ≤ N*N^4*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans (by decide) s.ten))
    _ = _ := by ring

lemma spread_mid (s : Scale m N B) (hb : b ≤ m*B^2) :
    spread m N B P b*P^2 ≤ N^5*B^2 := by
  apply Nat.le_of_mul_le_mul_left _ (s.start.trans_le s.length)
  calc
    _ = spread m N B P b*(m*P^2) := by ring
    _ ≤ N^5*(m*B^2) := spread_top s hb le_rfl
    _ = _ := by ring

lemma step_large (s : Scale m N B) (hp : 0 < P) (hl : P ≤ B) :
    N^23*P^2*B^4 < m*B^2 := by
  have hp' : N^23*P^2*B^2 < m :=
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2))).trans_eq
      (by ring : N^23*B^2*B^2 = N^23*B^4)).trans_lt (s.limit (by decide) (by decide))
  exact lt_of_eq_of_lt (by ring : N^23*P^2*B^4 = N^23*P^2*B^2*B^2)
    (Nat.mul_lt_mul_of_pos_right hp' (Nat.pow_pos (hp.trans_le hl)))

lemma fifth (s : Scale m N B) (hp : 0 < P) (hl : P ≤ B)
    (hb : N^23*P^2*B^4 < b) : (P*N^2)^5 < b := by
  refine lt_of_le_of_lt ?_ hb
  calc
    _ = N^10*P^2*P^3 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right s.start (by decide)))
      ((Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right (hp.trans_le hl) (by decide)))


end

end Steps.Box
