import Steps.SmallData
import Steps.MiddleData

/-! Unconditional rigidity for every length from four and every reduced height up to m². -/

namespace Steps

theorem low_rigidity {m a b S : ℕ} (hm : 4 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ window m) (hs : Covers m a b S)
    (ht : top m a b ≤ m ^ 2) : b = 1 ∧ a ≤ m := by
  rcases le_or_gt m 24 with h | h
  · exact Cert.short_cases hm h a b S ha hb hab hS hw hs ht
  rcases le_or_gt m 16383 with h' | h'
  · exact Cert.middle_cases h h' a b S ha hb hab hS hw hs ht
  exact tail_rigidity h' ha hb hab hS hw hs ht

end Steps
