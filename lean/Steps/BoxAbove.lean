import Steps.BoxModulus
import Steps.BoxMinorCounts
import Steps.BoxEnvelope

/-! The large-square bound for an arbitrary initial point. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 1024

theorem arbitrary_start {L : ℕ} (hn : Nat.factorial 10 ≤ N)
    (hm : N^500 ≤ m) (hu : m ≤ N^(L+1)) (hb : 0 < b) (hc : a.Coprime b)
    (hr : Rate m N) (hh : N^500*(top m a b)^13 ≤ m^43) :
    (largeRoots m (m/N) a b).card*N ≤ cost L*m := by
  obtain ⟨B,s,hs,he⟩ := envelope hn hm hh
  have ht : Height m N B a b := he
  refine apply_sections s.start (le_trans (by decide) s.long) hu hb hc (ht.top_le s) hr ?_
  intro S t x P hp h hg hl hx
  exact full_tier s hs ht hr hc hb hp h (fun i hi => ⟨hg _ hi,hl _ hi,hx _ hi⟩)

lemma low_top (hm : 0 < m) (hn : 0 < N) (hh : N^500*(top m a b)^13 ≤ m^43) :
    top m a b ≤ m^4 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
  rw [← pow_mul]
  exact ((Nat.le_mul_of_pos_left _ (Nat.pow_pos hn)).trans hh).trans
    (Nat.pow_le_pow_right hm (by decide))


end

end Steps.Box
