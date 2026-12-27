import Steps.BoxScaleCost
import Steps.BoxAltGrid

/-! Both determinant regimes fit in the same family of horizontal windows. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

theorem determinant_count (s : Scale m N B) (hs : Margin m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hd : N^23*P^2*B^4 < b) : S.card*N ≤ 42*m := by
  have hn := s.start
  have hv := fifth s hp hl hd
  have hk := hr.prices hb (hh.step s)
  refine windows (x:=x) (C:=21) (U:=P*N^2) (K:=N) (by positivity) hn hn
    (by rw [← pow_two]; exact s.square) (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (g _ hi).2.2).trans_eq (by ring)
  intro R hR X hw
  rcases R.eq_empty_or_nonempty with he|⟨j,hj⟩
  · simp [he]
  have h' := h.sub hR
  have g' := g.sub hR
  have hT := (h'.size hj).2.2.trans (hh.top_le s)
  have ht := h'.grid hc s.square (s.long.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))
    (hh.top_le s) hw hT (V:=spread m N B P b) (fun i hi =>
    ⟨g'.change h' s hh hp hw hi hj,g'.change h' s hh hp hw hj hi⟩)
  suffices hw' : R.card ≤ N*10+11 by omega
  rcases le_total b (m*B^2) with h₁|h₂
  · exact ht.translated hc hr.charges hk hv (mid_cost s h₁ hd)
  exact ht.mixed hc hr.charges hk hv (fun i hi =>
    (Nat.le_div_iff_mul_le (Nat.pow_pos hp)).mpr (g'.bounds h' s hh hi).1) (large_cost s hs hl h₂ hb)


end

end Steps.Box
