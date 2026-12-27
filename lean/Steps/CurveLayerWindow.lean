import Steps.CurveBandWindow

/-! The unamplified and amplified six-column bounds use the same tangent estimate. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma middle_window (s : Broad m N B) (hh : Height m N B a b) (he : Equipment L angled N)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hu : m ≤ N^(L+1)) (hd : m*P < N^20*b)
    (hq : 0 < Q) (hat : Q^10 ≤ m) (hbig : b^25 ≤ m^48) (ha : b^5 ≤ m^6*Q^38)
    (hQ : Q = 1 ∧ b^5 ≤ m^6 ∨ Band m N b Q)
    (hw : Inside S x X (span P Q N)) (hj : j ∈ S) : S.card ≤ 21*(N^4*Q) := by
  have ht := s.step hh
  have hx := band_grid s hh hc h g hp hw
  have hy := band_width s hh h g hp hw hj
  have hz : 0 < x j := by
    have ht' := (g _ hj).2.1
    exact Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt ht')
  have hs := tilted_band h g s hh hp (bend_size s hp hat hd) hw hj
  have hj' : radius m N P b (x j)*(m*P^2) ≤ N^14*x j*b := Nat.div_mul_le_self _ _
  have hf := six_cost s hb hq hz hbig ha (breadth_cases (P:=P) s) hj'
  rcases hQ with ⟨rfl,hb'⟩|hQ
  · rw [one_pow,mul_one] at hf
    rw [mul_one]
    exact (plain_six hx hc hb hr.charges (four_options hr hb ht)
      hz hy hs (direct_gap s hb hd hb') hf).trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
  have hw' := window_small s hl ((Nat.pow_le_pow_right hq (by decide : 8 ≤ 10)).trans hat)
  exact steep_grid hx hc (he.ready s.length hu hQ.lower) ht hw' hb hr hz hy hs
    (third_gap s hl hd hq) (label_cost s hb hq hp hz hl hat hj')
    (angle_choice s he hQ hb hz hj' (Nat.div_mul_le_self _ _)) hf

lemma window_partition (s : Broad m N B) (h : Tier m N P S t x) (hp : 0 < P)
    (hq : 0 < Q) (hat : Q^8 ≤ m)
    (count : ∀ R ⊆ S, ∀ X, Inside R x X (span P Q N) → ∀ j ∈ R, R.card ≤ 21*(N^4*Q)) :
    S.card*N ≤ 42*m := by
  have hn := s.start
  refine windows (x:=x) (C:=21) (U:=span P Q N) (K:=N^4*Q)
    (by unfold span;positivity) hn (by positivity) (room_for_windows s hat) (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (h _ hi).2.2).trans_eq (by unfold span;ring)
  intro R hR X hz
  rcases R.eq_empty_or_nonempty with he|⟨j,hj⟩
  · simp [he]
  exact count R hR X hz _ hj

end

end Steps.Curve
