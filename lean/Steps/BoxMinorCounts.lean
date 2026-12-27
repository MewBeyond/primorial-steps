import Steps.BoxNarrow
import Steps.BoxEndpoints
import Steps.BoxMajor

/-! The two line regimes and the two determinant regimes together cover every positive step. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma medium_count (s : Scale m N B) (hs : Margin m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hd : b ≤ N^23*P^2*B^4) (hu : (P*N^2)^3 < b) : S.card*N ≤ 2*m := by
  have hn := s.start
  have ht := medium_tight s hs hh hp hl hd
  have hk := hr.prices hb (hh.step s)
  refine windows (x:=x) (C:=1) (U:=P*N^2) (K:=N) (by positivity) hn hn
    (by rw [← pow_two];exact s.square) (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (g _ hi).2.2).trans_eq (by ring)
  intro R hR X hw
  rw [one_mul]
  exact (line_count hc ((h.sub hR).injective s.square hc) (h.sub hR)
    (g.sub hR) hw ht hu).trans ((Nat.pow_le_pow_left (by decide : 3 ≤ 5) _).trans hk)

lemma narrow_count (s : Scale m N B) (hs : Margin m N B) (hh : Height m N B a b)
    (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hd : b ≤ (P*N^2)^3) : S.card*N ≤ 4*m := by
  have hn := s.start
  have hk := grain_pos hn b
  have ht := narrow_tight s hs hh hl hb hd
  have hm := (Nat.mul_le_mul_left (grain N b) (Nat.le_self_pow (by decide : 2 ≠ 0) N)).trans
    (grain_length s hs hl hb hd)
  refine windows (x:=x) (C:=2) (U:=P*grain N b*N) (K:=grain N b) (by positivity) hn hk hm
    (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (g _ hi).2.2).trans_eq (by ring)
  intro R hR X hw
  exact two_ends ((h.sub hR).injective s.square hc) (h.sub hR) (g.sub hR) hw ht (grain_low s b)

theorem full_tier (s : Scale m N B) (hs : Margin m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P)
    (h : Points m N a b S t x) (g : Tier m N P S t x) : S.card*N ≤ 42*m := by
  rcases S.eq_empty_or_nonempty with he|⟨i,hi⟩
  · simp [he]
  have hl := (g.bounds h s hh hi).2
  rcases lt_or_ge (N^23*P^2*B^4) b with hd|hd
  · exact determinant_count s hs hh hr hc hb hp hl h g hd
  rcases lt_or_ge ((P*N^2)^3) b with hu|hu
  · have := medium_count s hs hh hr hc hb hp hl h g hd hu
    omega
  have := narrow_count s hs hh hc hb hp hl h g hu
  omega


end

end Steps.Box
