import Steps.StrictRates
import Steps.GlobalRates

/-! The first prime above a threshold, and the unconditional local comparison. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


noncomputable def firstPrime (t : ℕ) := Nat.find (Nat.exists_infinite_primes t)

lemma first_spec (t : ℕ) : t ≤ firstPrime t ∧ (firstPrime t).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes t)

lemma first_le {t u : ℕ} (h : t ≤ u) (hp : u.Prime) : firstPrime t ≤ u :=
  Nat.find_min' (Nat.exists_infinite_primes t) ⟨h,hp⟩

lemma first_at {t b : ℕ} (h : t ≤ b) (hb : b ≤ firstPrime t) :
    firstPrime b = firstPrime t := by
  apply le_antisymm (first_le hb (first_spec t).2)
  exact first_le (h.trans (first_spec b).1) (first_spec b).2

lemma square_supplied (t : ℕ) : ∃ p : ℕ, t ≤ p^2 ∧ p.Prime := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes t
  have := h.two_le
  exact ⟨p,by nlinarith,h⟩

noncomputable def rootPrime (t : ℕ) := Nat.find (square_supplied t)

lemma root_spec (t : ℕ) : t ≤ rootPrime t ^ 2 ∧ (rootPrime t).Prime :=
  Nat.find_spec (square_supplied t)

lemma root_le {t p : ℕ} (h : t ≤ p^2) (hp : p.Prime) : rootPrime t ≤ p :=
  Nat.find_min' (square_supplied t) ⟨h,hp⟩

def Winner (t c : ℕ) : Prop :=
  t ≤ c ∧ ∀ b : ℕ, t ≤ b → b ≠ c → rate c < rate b

lemma winner_iff {t c : ℕ} (ht : 2 ≤ t) (h : Winner t c) (b : ℕ) :
    best (above t) b ↔ b = c := by
  obtain ⟨hc,h⟩ := h
  constructor
  · rintro ⟨_,hb,hb'⟩
    by_contra hne
    exact (h b hb hne).not_ge (hb' c hc (by omega))
  rintro rfl
  refine ⟨by omega,hc,fun u hu _ => ?_⟩
  by_cases he : u = b
  · exact le_of_eq (congrArg rate he.symm)
  exact (h u hu he).le

def SmallGap (t : ℕ) : Prop :=
  (firstPrime t:ℝ) - t ≤ (Real.log t)^2

def RootGap (t : ℕ) : Prop :=
  (firstPrime t:ℝ) - t ≤ 22/25 * Real.sqrt t * Real.log t

def ComputedGaps : Prop := ∀ t : ℕ, 512 ≤ t → t ≤ 4 * 10^18 → SmallGap t
def AnalyticGaps : Prop := ∀ t : ℕ, 512 ≤ t → RootGap t

lemma between_beat {t b : ℕ} (ht : 2 ≤ t) (h : t ≤ b) (hb : b < firstPrime t)
    (hg : 512 ≤ t → SmallGap t) : rate (firstPrime t) < rate b := by
  have hn : ¬b.Prime := fun hp => hb.not_ge (first_le h hp)
  by_cases hs : t < 512
  · have hx := first_le (by omega : t ≤ 521) (by decide +kernel)
    obtain ⟨q,hq,hb',he⟩ := first_intervals (ht.trans h) (by omega : b < 521) hn
    rcases (first_le (h.trans hb') hq).eq_or_lt with hh | hh
    · rwa [hh]
    exact (prime_beats_later (first_spec t).2 hh).trans he
  apply beat_log_square (by omega : 512 ≤ b) hn (first_spec t).2 hb.le
  have ht' : (0:ℝ) < t := by positivity
  have hh : (t:ℝ) ≤ b := by exact_mod_cast h
  have hu := pow_le_pow_left₀ (Real.log_natCast_nonneg t)
    (Real.log_le_log ht' hh) 2
  have hl := hg (by omega)
  unfold SmallGap at hl
  linarith only [hh,hl,hu]

theorem local_first {t : ℕ} (ht : 2 ≤ t) (hg : 512 ≤ t → SmallGap t) :
    Winner t (firstPrime t) := by
  refine ⟨(first_spec t).1,fun b h hb => ?_⟩
  rcases lt_or_gt_of_ne hb with hu|hu
  · exact between_beat ht h hu hg
  exact prime_beats_later (first_spec t).2 hu

theorem first_to_limit (hc : ComputedGaps) {t : ℕ} (ht : 2 ≤ t) (hh : t ≤ 4*10^18) :
    Winner t (firstPrime t) := local_first ht (fun hs => hc t hs hh)

end Steps.Slope
