import Steps.BoxLinear
import Steps.BoxDrift

/-! The two eight-column regimes, with and without a correction for slope. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b U V W X Z K z i j : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

theorem tangent_count (s : Scale m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hd : b ≤ N^23*P^2*B^4) (hb' : B^2 ≤ b) (hv : (P*N^2)^5 < b) : S.card*N ≤ 42*m := by
  have hn := s.start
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
  have hz : 0 < x j := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt (g' _ hj).2.1)
  refine ht.tangent (A:=2*(t j:ℤ)) (C:= -2*(t j:ℤ)*((x j:ℤ)-X))
    hc hr.charges hk hv hz ?_ (drift_cost s hl hd hb (hd.trans (step_large s hp hl).le) hz)
  intro i hi
  have he := drift_band h' g' s hh hp hb' hw hi hj
  have hh' : |drift (x j) (t j) (x i) (t i)| ≤ (thickness m N P b (x j):ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast he
  convert hh' using 2
  unfold drift
  ring

theorem translated_count (s : Scale m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hd : N^23*P^2*B^4 < b) (h₁ : b ≤ m*B^2) : S.card*N ≤ 42*m := by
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
  exact ht.translated hc hr.charges hk hv (mid_cost s h₁ hd)


end

end Steps.Box
