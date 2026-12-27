import Steps.CurveWideWindow
import Steps.CurveAdaptiveLayer
import Steps.BoxModulus

/-! Unconditional large-square estimate for arbitrary starting points. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 60000

theorem wide_layer (s : Wide m N B) (hh : Height m N B a b)
    (he : Equipment L balanced N) (hn : 2^1755 ≤ N)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hu : m ≤ N^(L+1)) : S.card*N ≤ 42*m := by
  rcases le_or_gt (N^40*b) (m*P) with hd|hd
  · exact (adaptive_layer s hh hr hc hb hp hl h g hd).trans (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨Q,hQ⟩ := aperture s hp hn
  have hq := s.start.trans_le hQ.low
  have hN := s.start
  have hm : N^4*Q*N ≤ m := by
    calc
      _ = N^5*Q := by ring
      _ ≤ N^7*Q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN (by decide))
      _ ≤ m := wide_room s (hQ.small s hl)
  refine windows (x:=x) (C:=21) (U:=span P Q N) (K:=N^4*Q)
    (by unfold span;positivity) hN (by positivity) hm (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (g _ hi).2.2).trans_eq (by unfold span;ring)
  intro R hR X hz
  rcases R.eq_empty_or_nonempty with he'|⟨j,hj⟩
  · simp [he']
  exact wide_window s hh he hQ hr hc hb hp hl (h.sub hR) (g.sub hR) hu hd hz hj

theorem wide_count (he : Equipment L balanced N) (hn : 2^1755 ≤ N) (hm : N^50000 ≤ m) (hu : m ≤ N^(L+1))
    (hb : 0 < b) (hc : a.Coprime b) (hr : Rate m N) (hh : N^12000*(top m a b)^234 ≤ m^913) :
    top m a b ≤ m^4 ∧ (largeRoots m (m/N) a b).card*N ≤ cost L*m := by
  obtain ⟨B,s,he'⟩ := wide_envelope he.ten hm hh
  have ht : Height m N B a b := he'
  have hx := s.height ht
  refine ⟨hx,apply_sections s.start (le_trans (by decide) s.long) hu hb hc hx hr ?_⟩
  intro S t x P hP hz hg hl hx'
  rcases S.eq_empty_or_nonempty with hr'|⟨i,hi⟩
  · simp [hr']
  have g : Tier m N P S t x := fun j hj => ⟨hg _ hj,hl _ hj,hx' _ hj⟩
  exact wide_layer s ht he hn hr hc hb hP (s.bounds hz ht g hi).2 hz g hu

end

end Steps.Curve
