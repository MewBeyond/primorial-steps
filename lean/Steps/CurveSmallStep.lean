import Steps.CurveFineBins

/-! Two linear ranges for the fifth-power envelope. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 60000

theorem grouped (s : Broad m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hd : b ≤ (P*N^2)^3) : S.card*N ≤ 4*m := by
  have hn := s.start
  have hk : 0 < groups P N := Nat.mul_pos (rounds_pos P) (Nat.pow_pos hn)
  obtain ⟨hK,h₁,h₂⟩ := short_budget s hl hp hd
  have ht := tight_core hn hh hK h₁ h₂
  have hm := (Nat.mul_le_mul_left (groups P N*N) (Nat.le_self_pow (by decide : 2 ≠ 0) N)).trans hK
  refine windows (x:=x) (C:=2) (U:=P*(groups P N*N)*N) (K:=groups P N*N) (by positivity) hn
    (by positivity) hm (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (g _ hi).2.2).trans_eq (by ring)
  intro R hR X hw
  exact (flexible_pieces s.unit hk (fun _ => short_thirds s hb hd) hc
    (h.sub hR) (g.sub hR) hw ht).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by decide : 3 ≤ 5) _).trans (hr.prices hb (s.step hh)))))

lemma short_line (s : Broad m N B) (hh : Height m N B a b) (hp : 0 < P)
    (hd : N^20*b ≤ m*P) : Tight m N P a b (P*N^2) := by
  have hn : 32 ≤ N := le_trans (by decide) s.big
  have h₀ : 24 ≤ N := by omega
  rw [show P*N^2=P*N*N by ring]
  refine tight_core s.start hh ?_ ?_ ?_
  · rw [← pow_succ']
    exact (Nat.pow_le_pow_right s.start (by decide : 3 ≤ 500)).trans s.unit.2.2.1
  · calc
      _ ≤ N*B^2*N^3*N^7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ h₀))
      _ = N^11*B^2 := by ring
      _ ≤ m*P := (s.limit (by decide) (by decide)).le.trans (Nat.le_mul_of_pos_right _ hp)
  calc
    _ ≤ N*b*N*N^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ hn))
    _ = N^5*b := by ring
    _ ≤ N^20*b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right s.start (by decide))
    _ ≤ _ := hd

theorem line_range (s : Broad m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hd : N^20*b ≤ m*P) (hu : (P*N^2)^3 < b) : S.card*N ≤ 2*m := by
  have hn := s.start
  have ht := short_line s hh hp hd
  have hk := hr.prices hb (s.step hh)
  refine windows (x:=x) (C:=1) (U:=P*N^2) (K:=N) (by positivity) hn hn
    (by rw [← pow_two];exact s.unit.square) (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (g _ hi).2.2).trans_eq (by ring)
  intro R hR X hw
  rw [one_mul]
  exact (line_count hc ((h.sub hR).injective s.unit.square hc) (h.sub hR)
    (g.sub hR) hw ht hu).trans ((Nat.pow_le_pow_left (by decide : 3 ≤ 5) _).trans hk)

lemma third_gap (s : Broad m N B) (hl : P ≤ B) (hd : m*P < N^20*b) (hq : 0 < Q) :
    span P Q N^3 < b*Q^3 := by
  refine Nat.lt_of_mul_lt_mul_left (a:=N^20) ?_
  unfold span
  calc
    _ = N^35*P^2*(P*Q^3) := by ring
    _ ≤ m*(P*Q^3) := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hl _)).trans (s.limit (by decide) le_rfl).le)
    _ = m*P*Q^3 := by ring
    _ < N^20*b*Q^3 := Nat.mul_lt_mul_of_pos_right hd (by positivity)
    _ = _ := by ring

lemma direct_gap (s : Broad m N B) (hb : 0 < b)
    (hd : m*P < N^20*b) (ht : b^5 ≤ m^6) : span P 1 N^4 < b := by
  have hm := s.positive
  have hn := s.start
  have h : N^100*b^3 < m^4 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      _ = N^500*(b^5)^3 := by ring
      _ ≤ N^500*(m^6)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      _ < m^2*(m^6)^3 := Nat.mul_lt_mul_of_pos_right (s.save (by decide)) (by positivity)
      _ = _ := by ring
  refine Nat.lt_of_mul_lt_mul_right (a:=m^4) ?_
  unfold span
  calc
    _ = N^20*(m*P)^4 := by ring
    _ ≤ N^20*(N^20*b)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd.le _)
    _ = b*(N^100*b^3) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left h hb

end

end Steps.Curve
