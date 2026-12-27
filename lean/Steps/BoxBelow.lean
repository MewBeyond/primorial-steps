import Steps.BoxPieces
import Steps.BoxPieceCost
import Steps.BoxTangent

/-! The two small-step estimates and both medium-step estimates. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b U V W X Z K z i j : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma fifth_count (s : Scale m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hd : b ≤ (P*N^2)^5 ∨ b ≤ B^2) (hu : (P*N^2)^3 < b) : S.card*N ≤ 2*m := by
  have hn := s.start
  have ht := fifth_tight s hh hp hl hd
  have hk := hr.prices hb (hh.step s)
  refine windows (x:=x) (C:=1) (U:=P*N^2) (K:=N) (by positivity) hn hn
    (by rw [← pow_two];exact s.square) (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (g _ hi).2.2).trans_eq (by ring)
  intro R hR X hw
  rw [one_mul]
  exact (line_count hc ((h.sub hR).injective s.square hc) (h.sub hR)
    (g.sub hR) hw ht hu).trans ((Nat.pow_le_pow_left (by decide : 3 ≤ 5) _).trans hk)

lemma piece_count (s : Scale m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hd : b ≤ (P*N^2)^3) : S.card*N ≤ 4*m := by
  have hn := s.start
  have hk : 0 < bins P N := Nat.mul_pos hp (Nat.pow_pos hn)
  have ht := piece_tight s hh hl hd
  have hm := (Nat.mul_le_mul_left (bins P N*N) (Nat.le_self_pow (by decide : 2 ≠ 0) N)).trans
    (piece_length s hl)
  refine windows (x:=x) (C:=2) (U:=P*(bins P N*N)*N) (K:=bins P N*N) (by positivity) hn
    (by positivity) hm (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (g _ hi).2.2).trans_eq (by ring)
  intro R hR X hw
  exact (both_pieces s hb hp hd hc (h.sub hR) (g.sub hR) hw ht).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by decide : 3 ≤ 5) _).trans (hr.prices hb (hh.step s)))))

theorem below_count (s : Scale m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (ht : b ≤ m*B^2) : S.card*N ≤ 42*m := by
  rcases lt_or_ge (N^23*P^2*B^4) b with hd|hd
  · exact translated_count s hh hr hc hb hp hl h g hd ht
  rcases lt_or_ge ((P*N^2)^3) b with hu|hu
  · by_cases he : b ≤ (P*N^2)^5 ∨ b ≤ B^2
    · have := fifth_count s hh hr hc hb hp hl h g he hu
      omega
    exact tangent_count s hh hr hc hb hp hl h g hd (by omega) (by omega)
  have := piece_count s hh hr hc hb hp hl h g hu
  omega


end

end Steps.Box
