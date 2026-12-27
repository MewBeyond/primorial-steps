import Steps.CurveWide

/-! The same prime scale for all layers, with bounds for separation and short clusters. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 200000

structure Aperture (m N P Q : ℕ) : Prop where
  low : N ≤ Q
  cap : Q^1755 ≤ m^94*P^351
  reach : m^94*P^351 ≤ N*Q^1755

lemma aperture (s : Wide m N B) (hp : 0 < P) (hn : 2^1755 ≤ N) :
    ∃ Q, Aperture m N P Q := by
  have hm := s.positive
  obtain ⟨q,_,hl,hu⟩ := choose_root (by decide : 0 < 1755)
    (by decide : 0 < 1) (by positivity : 0 < m^94*P^351) hn
  rw [one_mul] at hl hu
  refine ⟨q,?_,hl,hu⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 1755 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ s.start
  rw [← pow_succ']
  exact (s.save (by decide : 1756 < 50000*94)).le.trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans hu)

namespace Aperture

lemma small (s : Wide m N B) (h : Aperture m N P Q) (hl : P ≤ B) :
    Q^6 ≤ m := by
  have ht : P^2 ≤ m := (Nat.pow_le_pow_left hl 2).trans
    (by simpa using (s.limit (d:=0) (e:=2) (by decide) (by decide)).le)
  apply (Nat.pow_le_pow_iff_left (by decide : 1755 ≠ 0)).mp
  calc
    _ = (Q^1755)^6 := by ring
    _ ≤ (m^94*P^351)^6 := Nat.pow_le_pow_left h.cap _
    _ = m^564*(P^2)^1053 := by ring
    _ ≤ m^564*m^1053 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = m^1617 := by ring
    _ ≤ _ := Nat.pow_le_pow_right s.positive (by decide)

lemma paired (s : Wide m N B) (h : Aperture m N P Q) (hl : P ≤ B)
    (hd : m*P < N^40*b) : (2*Q^2)^4 < b := by
  have ht : P^2 ≤ m := (Nat.pow_le_pow_left hl 2).trans
    (by simpa using (s.limit (d:=0) (e:=2) (by decide) (by decide)).le)
  have hn : 16 ≤ N := le_trans (by decide) s.big
  refine Nat.lt_of_mul_lt_mul_left (a:=N^40) (lt_of_le_of_lt ?_ hd)
  calc
    _ = 16*N^40*Q^8 := by ring
    _ ≤ N*N^40*Q^8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
    _ ≤ _ := by
      apply (Nat.pow_le_pow_iff_left (by decide : 3510 ≠ 0)).mp
      calc
        _ = N^143910*(Q^1755)^16 := by ring
        _ ≤ m^953*(m^94*P^351)^16 := Nat.mul_le_mul (s.save (by decide)).le (Nat.pow_le_pow_left h.cap _)
        _ = m^2457*(P^2)^1053*P^3510 := by ring
        _ ≤ m^2457*m^1053*P^3510 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
        _ = _ := by ring

end Aperture

end

end Steps.Curve
