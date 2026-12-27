import Steps.CurveCost
import Steps.CurveGrid
import Steps.BoxModulus

/-! Initial portions of reduced classes up to b³ ≤ N m⁸. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X U V M Q N m P L : ℕ}

set_option exponentiation.threshold 60000

lemma Range.step (h : Range m N Q b) : b ≤ m^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [← pow_mul]
  exact h.2.2.2.2.trans ((Nat.mul_le_mul_right _ h.long).trans_eq (by ring))

lemma Range.height (h : Range m N Q b) (ht : top m a b ≤ m*b) : top m a b ≤ m^4 :=
  ht.trans ((Nat.mul_le_mul_left _ h.step).trans_eq (by ring))

theorem count_layer (h : Points m N a b S t x) (hR : Range m N Q b)
    (hp : 0 < P) (hb : 0 < b) (hc : a.Coprime b) (ht : top m a b ≤ m*b)
    (hr : Rate m N) (hs : Supply Q N (m^4))
    (hg : ∀ i ∈ S, m < t i*N^3)
    (hl : ∀ i ∈ S, m*P < x i*N) (hu : ∀ i ∈ S, x i ≤ m*P) : S.card*N ≤ 42*m := by
  have hn := hR.large
  have hq := hn.trans hR.ordered
  have hm := hn.trans hR.long
  have hm' : 253 ≤ m^4 := le_trans (by omega) (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hb' := hR.step.trans (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
  rcases S.eq_empty_or_nonempty with h₀|⟨z,hz⟩
  · simp [h₀]
  let V := N^2*b/(m*P^2)
  have hv (i) (hi : i ∈ S) : t i ≤ V :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (h.shelf (by omega) ht hg hl hi).2
  have hx := (h.shelf (by omega) ht hg hl hz).1
  have hw : V*(m*P^2) ≤ N^2*b := Nat.div_mul_le_self _ _
  refine windows (x:=x) (C:=21) (U:=span P Q N) (K:=N^4*Q)
    (by unfold span;positivity) (by omega) (by positivity) hR.windows (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (hu _ hi)).trans_eq (by unfold span;ring)
  intro R hsub X hw'
  have hj := (h.sub hsub).grid hc (hR.save (by decide)).le (by omega) (hR.height ht) hw'
    (Nat.zero_le _) (V:=V) (fun i hi => ⟨by simpa using hv _ (hsub hi),Nat.zero_le _⟩)
  exact grid_count hj hc hm' (by omega) (by omega) hb' hr.charges (hr.prices hb hb') hs
    (diameter hR hb hx) (cost_first hR hb hx hw) (cost_fine hR hb hx hw)

theorem initial_count (hn : Nat.factorial 253 ≤ N) (hm : N^50000 ≤ m) (hu : m ≤ N^(L+1))
    (hp : 2^(stock L+1) ≤ N) (hQ : Q^10 ≤ m) (hQ' : m ≤ N*Q^10)
    (hb : 0 < b) (hc : a.Coprime b) (ht : top m a b ≤ m*b)
    (hr : Rate m N) (hz : b^3 ≤ N*m^8) :
    (largeRoots m (m/N) a b).card*N ≤ cost L*m := by
  have hR : Range m N Q b := ⟨hn,hm,hQ,hQ',hz⟩
  have hs := supply hR.positive hR.ordered hu hp
  have hpos := hR.positive
  refine apply_sections (by omega) (hpos.trans_le hR.long) hu hb hc (hR.height ht) hr ?_
  intro S t x P hp' h hg hl hx
  exact count_layer h hR hp' hb hc ht hr hs hg hl hx


end

end Steps.Curve
