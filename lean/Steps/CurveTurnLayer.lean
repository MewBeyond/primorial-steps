import Steps.CurveTranslated
import Steps.CurveTurnCost

/-! Long windows control the range b at least m times B squared. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {S R : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M Q N m P B L : ℕ}

set_option exponentiation.threshold 60000

theorem high_layer (h : Points m N a b S t x) (g : Tier m N P S t x) (hQ : Turn m N Q)
    (s : Scale m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hs : Supply Q N (m^4)) (hc : a.Coprime b) (hb : 0 < b)
    (hp : 0 < P) (hl : P ≤ B) (ht : m*B^2 ≤ b) : S.card*N ≤ 42*m := by
  have hn := hQ.high
  have hq := hn.trans hQ.ordered
  have hm := hn.trans s.length
  have hm' : 253 ≤ m^4 := hm.trans (Nat.le_self_pow (by decide) _)
  have hb' := hh.step s
  let V := fluctuationWidth m N B P b (Q*N^3)
  let W := m*B^2/P^2
  have hv : V*(m*P^2) ≤ N^8*Q*b := fluctuation_bound hQ ht
  have hw : W*P^2 ≤ m*B^2 := Nat.div_mul_le_self _ _
  have hu (i) (hi : i ∈ S) : t i ≤ W :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos hp)).mpr (g.bounds h s hh hi).1
  refine windows (x:=x) (C:=21) (U:=span P Q N) (K:=N^4*Q)
    (by unfold span;positivity) (by omega) (by positivity) hQ.windows (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (g _ hi).2.2).trans_eq (by unfold span;ring)
  intro R hR X hz
  rcases R.eq_empty_or_nonempty with he|⟨j,hj⟩
  · simp [he]
  have hj' := (h.sub hR).grid hc s.square (by omega) (hh.top_le s) hz (Nat.zero_le _)
    (V:=W) (fun i hi => ⟨by simpa using hu _ (hR hi),Nat.zero_le _⟩)
  have hz' : Inside R x X (P*N^2*(Q*N^3)) := by
    rw [show P*N^2*(Q*N^3)=span P Q N by unfold span;ring]
    exact hz
  exact centered_grid hj' hc hm' hn (by omega) hb' hb hr.charges (hr.prices hb hb') hs
    (T:=t j) (V:=V) (fun i hi =>
      ⟨(g.sub hR).fluctuation (h.sub hR) s hh hp hz' hi hj,
       (g.sub hR).fluctuation (h.sub hR) s hh hp hz' hj hi⟩)
    (hQ.wide s hl ht) (high_coarse hQ s hl hb hv hw) (high_fine hQ s hl hb hv hw)


end

end Steps.Curve
