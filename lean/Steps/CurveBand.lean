import Steps.CurveSmallStep

/-! Intermediate widths and the upper range of the eight-column estimate. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 60000

structure Band (m N b Q : ℕ) : Prop where
  lower : N ≤ Q
  floor : m^6 ≤ b^5
  cap : b^25 ≤ m^48
  track : Q^38*m^6 ≤ N^38*b^5
  reach : b^5 ≤ m^6*Q^38

structure Peak (m N b Q : ℕ) : Prop where
  wide : m^48 ≤ b^25
  lower : m^3 ≤ N*Q^25
  upper : Q^25 ≤ m^3

lemma medium_choice (s : Broad m N B) (h₁ : m^6 ≤ b^5) (h₂ : b^25 ≤ m^48)
    (he : 2^38 ≤ N) : ∃ Q, Band m N b Q := by
  have hm := s.positive
  have hn := s.start
  obtain ⟨q,hq,hl,hu⟩ := choose_root (by decide : 0 < 38) (by positivity) h₁ he
  refine ⟨N*q,Nat.le_mul_of_pos_right _ hq,h₁,h₂,?_,hu.trans ?_⟩
  · rw [mul_pow,mul_assoc,mul_comm (q^38)]
    exact Nat.mul_le_mul_left _ hl
  calc
    _ ≤ N^38*(m^6*q^38) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ = _ := by ring

lemma peak_choice (s : Broad m N B) (h : m^48 ≤ b^25)
    (he : 2^38 ≤ N) : ∃ Q, N ≤ Q ∧ Peak m N b Q := by
  have he' : 2^25 ≤ N := le_trans (by decide) he
  have hm : 0 < m^3 := Nat.pow_pos s.positive
  obtain ⟨q,_,hl,hu⟩ := choose_root (by decide : 0 < 25) (by decide : 0 < 1) hm he'
  rw [one_mul] at hl hu
  refine ⟨q,?_,h,hu,hl⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 25 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ s.start
  rw [← pow_succ']
  exact (s.save (by decide : 26 < 50000*3)).le.trans hu

lemma Peak.roof (h : Peak m N b Q) (s : Broad m N B) : Q^8 ≤ m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 25 ≠ 0)).mp
  calc
    _ = (Q^25)^8 := by ring
    _ ≤ (m^3)^8 := Nat.pow_le_pow_left h.upper _
    _ = m^24 := by ring
    _ ≤ _ := Nat.pow_le_pow_right s.positive (by decide)

lemma Band.roof (h : Band m N b Q) (s : Broad m N B) : Q^10 ≤ m := by
  have hm := s.positive
  apply (Nat.pow_le_pow_iff_left (by decide : 19 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^30 by positivity)
  calc
    _ = (Q^38*m^6)^5 := by ring
    _ ≤ (N^38*b^5)^5 := Nat.pow_le_pow_left h.track _
    _ = N^190*(b^25) := by ring
    _ ≤ m^1*m^48 := Nat.mul_le_mul (s.save (by decide)).le h.cap
    _ = _ := by ring

lemma room_for_windows (s : Broad m N B) (h : Q^8 ≤ m) :
    (N^4*Q)*N ≤ m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
  calc
    _ = N^40*Q^8 := by ring
    _ ≤ m^7*m := Nat.mul_le_mul (s.save (by decide)).le h
    _ = _ := by ring

lemma window_small (s : Broad m N B) (hl : P ≤ B) (hq : Q^8 ≤ m) :
    span P Q N ≤ m^4 := by
  have hp : P ≤ m := hl.trans (show B ≤ m from by
    simpa using (s.limit (d:=0) (e:=1) (by decide) (by decide)).le)
  have ht := (Nat.le_self_pow (by decide : 8 ≠ 0) Q).trans hq
  unfold span
  exact (Nat.mul_le_mul (Nat.mul_le_mul hp ht)
    (s.save (by decide : 5 < 50000*2)).le).trans_eq (by ring)

lemma band_room (s : Broad m N B) (h : Q^10 ≤ m) :
    N^35*B^2*Q^2 < m := by
  have hm := s.positive
  apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=N^3825) ?_
  have hgain : 1 < N^3825 := one_lt_pow₀ s.base (by decide)
  calc
    _ = ((N^2000*B^5)^2*(Q^10)^1)*1 := by ring
    _ ≤ ((m^2)^2*(m)^1)*1 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_left s.space 2)
      (Nat.pow_le_pow_left h 1))
    _ < ((m^2)^2*(m)^1)*N^3825 := Nat.mul_lt_mul_of_pos_left
      hgain (by positivity)
    _ = _ := by ring

lemma bend_size (s : Broad m N B) (hp : 0 < P)
    (h : Q^10 ≤ m) (h₀ : m*P < N^20*b) : B^2*Q^2 ≤ b := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos s.start : 0 < N^20)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right s.start (by decide : 20 ≤ 35)))).trans
    (((band_room s h).le.trans (Nat.le_mul_of_pos_right m hp)).trans h₀.le)

end

end Steps.Curve
