import Steps.CurveAdaptiveWindow

/-! The complete line range with one choice of the window length. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 60000

lemma adapt_tight (s : Wide m N B) (hh : Height m N B a b)
    (hp : 0 < P) (hd : N^40*b ≤ m*P) : Tight m N P a b (P*N^10) := by
  have hn : 32 ≤ N := le_trans (by decide) s.big
  have h₀ : 24 ≤ N := by omega
  rw [show P*N^10=P*N^9*N by ring]
  refine tight_core s.start hh ?_ ?_ ?_
  · rw [← pow_add]
    exact (Nat.pow_le_pow_right s.start (by decide : 9+2 ≤ 500)).trans s.unit.2.2.1
  · calc
      _ ≤ N*B^2*(N^9)^3*N^7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ h₀))
      _ = N^35*B^2 := by ring
      _ ≤ m*P := (s.limit (by decide) (by decide)).le.trans (Nat.le_mul_of_pos_right _ hp)
  calc
    _ ≤ N*b*N^9*N^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ hn))
    _ = N^13*b := by ring
    _ ≤ N^40*b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right s.start (by decide))
    _ ≤ _ := hd

theorem adaptive_layer (s : Wide m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hd : N^40*b ≤ m*P) : S.card*N ≤ 4*m := by
  have hn := s.start
  have ht := adapt_tight s hh hp hd
  have hm : N^9*N ≤ m := by
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right s.start (by decide : 10 ≤ 500)).trans s.unit.2.2.1
  refine windows (x:=x) (C:=2) (U:=P*N^10) (K:=N^9) (by positivity) hn
    (by positivity) hm (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (g _ hi).2.2).trans_eq (by ring)
  intro R hR X hw
  rw [show N^9 = N^8*N by ring]
  exact adaptive_window s hh hr hc hb hp hl (h.sub hR) (g.sub hR) hw ht

end

end Steps.Curve
