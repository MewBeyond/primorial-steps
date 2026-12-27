import Steps.SupportBound

/-! One multiplier works at every translate, even with arbitrary offsets. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical

variable {q : ℕ} [NeZero q] {ι : Type} {r : ℕ}

lemma enough_mass {q w c r : ℕ} (h : q*c < w) (hr : 0 < r) (hl : r ≤ q) :
    (q-r)*(w+r*c) < q*w := by
  have ha := Nat.mul_lt_mul_of_pos_left h hr
  have hb := Nat.mul_le_mul_right (r*c) (Nat.sub_le q r)
  have ht := congrArg (fun z : ℕ => z*w) (Nat.sub_add_cancel hl)
  nlinarith only [ha,hb,ht]

theorem cover {s : Finset ι} {a : ι → ZMod q} (b : ι → ZMod q)
    (hr : 0 < r) (hl : r ≤ q) (hm : q*overlap s a < (s.card*r)^2) :
    ∃ t : ZMod q, ∀ x : ZMod q, ∃ i ∈ s, (x+(b i+t*a i)).val < 2*r := by
  by_contra! hn
  have hh (t : ZMod q) :
      (s.card*r)^2 ≤ (q-r)*∑ x : ZMod q, (total s a b r t x)^2 := by
    obtain ⟨x,hx⟩ := hn t
    rw [← first s a b hl t]
    exact (supported_cauchy _).trans (Nat.mul_le_mul_right _ (support_size hl hx))
  have ht := sum_le_sum (s := univ) (fun t _ => hh t)
  rw [sum_const,Finset.card_univ,ZMod.card,smul_eq_mul,← mul_sum] at ht
  exact (enough_mass hm hr hl).not_ge (ht.trans
    (Nat.mul_le_mul_left _ (second s a b hl)))

end Steps.Grid
