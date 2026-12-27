import Steps.BoxWindows

/-! A single auxiliary scale controls all four ranges of the step. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

set_option exponentiation.threshold 1024

def Scale (m N B : ℕ) := Nat.factorial 10 ≤ N ∧ 0 < B ∧ N^500 ≤ m ∧ N^50*B^4 ≤ m

def Margin (m N B : ℕ) := N^100*B^13 ≤ m^2

def Height (m N B a b : ℕ) := N^5*top m a b ≤ m^3*B^2

variable {m N B a b u v : ℕ}

lemma Scale.big (s : Scale m N B) : Nat.factorial 10 ≤ N := s.1
lemma Scale.pos (s : Scale m N B) : 0 < B := s.2.1
lemma Scale.ten (s : Scale m N B) : 10 ≤ N := le_trans (by decide) s.1
lemma Scale.start (s : Scale m N B) : 0 < N := lt_of_lt_of_le (by decide) s.1
lemma Scale.square (s : Scale m N B) : N^2 ≤ m :=
  (Nat.pow_le_pow_right s.start (by decide : 2 ≤ 500)).trans s.2.2.1
lemma Scale.length (s : Scale m N B) : N ≤ m :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans s.square
lemma Scale.long (s : Scale m N B) : 10 ≤ m := s.ten.trans s.length

lemma Margin.scale (h : Margin m N B) (hn : Nat.factorial 10 ≤ N) (hB : 0 < B)
    (hm : N^500 ≤ m) : Scale m N B := by
  refine ⟨hn,hB,hm,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by decide : 4*2 ≤ 13))).trans h

lemma Scale.limit (s : Scale m N B) (hu : u < 50) (hv : v ≤ 4) :
    N^u*B^v < m := by
  have hn : 1 < N := lt_of_lt_of_le (by decide) s.ten
  have hB := s.pos
  refine lt_of_lt_of_le ?_ s.2.2.2
  exact (Nat.mul_lt_mul_of_pos_right ((Nat.pow_lt_pow_iff_right hn).mpr hu)
    (Nat.pow_pos hB)).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hv))

lemma Scale.save (s : Scale m N B) (hs : Margin m N B) (hu : u < 100) (hv : v ≤ 13) :
    N^u*B^v < m^2 := by
  have hn : 1 < N := lt_of_lt_of_le (by decide) s.ten
  have hB := s.pos
  refine lt_of_lt_of_le ?_ hs
  exact (Nat.mul_lt_mul_of_pos_right ((Nat.pow_lt_pow_iff_right hn).mpr hu)
    (Nat.pow_pos hB)).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hv))

lemma Scale.half (s : Scale m N B) (hs : Margin m N B) (hu : u ≤ 49) (hv : v ≤ 6) :
    N^u*B^v < m := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul]
  exact s.save hs (by omega) (by omega)

lemma Scale.squareB (s : Scale m N B) : B^2 ≤ m := by
  simpa using (s.limit (u:=0) (v:=2) (by decide) (by decide)).le

lemma Height.top_le (h : Height m N B a b) (s : Scale m N B) :
    top m a b ≤ m^4 := by
  refine ((Nat.le_mul_of_pos_left _ (Nat.pow_pos s.start)).trans h).trans ?_
  exact (Nat.mul_le_mul_left _ s.squareB).trans_eq (by ring)

lemma Height.step (h : Height m N B a b) (s : Scale m N B) : b ≤ m^4 := by
  have := s.long
  exact ((Nat.le_mul_of_pos_left b (by omega : 0 < m-1)).trans
    (Nat.le_add_left _ _)).trans (h.top_le s)


end

end Steps.Box
