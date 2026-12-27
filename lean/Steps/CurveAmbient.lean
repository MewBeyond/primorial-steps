import Steps.BoxRaised
import Steps.BoxBelow
import Steps.CurveTurnLayer
import Steps.BoxModulus

/-! Large square divisors on arbitrary translated progressions, up to N^500 H^2 ≤ m^7. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {S R : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M Q N m P B L : ℕ}

set_option exponentiation.threshold 60000

theorem translated_count (h : Turn m N Q) (hu : m ≤ N^(L+1)) (hp : 2^(stock L+1) ≤ N)
    (hb : 0 < b) (hc : a.Coprime b) (hr : Rate m N) (hh : N^500*(top m a b)^2 ≤ m^7) :
    (largeRoots m (m/N) a b).card*N ≤ cost L*m := by
  have hs := supply h.up h.ordered hu hp
  obtain ⟨B,s,he⟩ := raised_envelope ((Nat.factorial_le (by decide : 10 ≤ 253)).trans h.1)
    ((Nat.pow_le_pow_right (Nat.zero_lt_of_lt h.up) (by decide : 500 ≤ 50000)).trans h.2.1) hh
  have ht : Height m N B a b := he
  refine apply_sections s.start (le_trans (by decide) s.long) hu hb hc (ht.top_le s) hr ?_
  intro S t x P hP hz hg hl hx
  rcases S.eq_empty_or_nonempty with hr'|⟨i,hi⟩
  · simp [hr']
  have g : Tier m N P S t x := fun j hj => ⟨hg _ hj,hl _ hj,hx _ hj⟩
  have hpb := (g.bounds hz s ht hi).2
  rcases le_total b (m*B^2) with h'|h'
  · exact below_count s ht hr hc hb hP hpb hz g h'
  exact high_layer hz g h s ht hr hs hc hb hP hpb h'


end

end Steps.Curve
