import Steps.Short

/-! A decreasing series of height bounds. The last row uses the binary gain. -/

-- Only definitional reduction is needed, including for the finite tests.
noncomputable section

namespace Steps.Cert

noncomputable def chain (l r W h : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (c,t,D) :: rows =>
    reserveOK l h t D &&
    if c = 0 then decide (W * D < 2 ^ gain (l - 1))
    else decide (W * D < c ^ (l - 1)) && chain l r W (c * (r - 1) - 1) rows

lemma chain_sound {l r W h m a b S : ℕ} {rows : List (ℕ × ℕ × ℕ)}
    (hm : 4 ≤ m) (hl : l ≤ m) (hr : m ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hS : 0 < S)
    (hw : S ≤ W) (hs : Covers m a b S) (ht : top m a b ≤ h)
    (hc : chain l r W h rows = true) : b = 1 ∧ a ≤ m := by
  induction rows generalizing h with
  | nil => simp [chain] at hc
  | cons u rows ih =>
    obtain ⟨c, t, D⟩ := u
    rw [chain, Bool.and_eq_true] at hc
    obtain ⟨hD, hd⟩ := reserve_sound hl ha hab hs ht hc.1
    have hpos := Nat.mul_pos hS hD
    have hu := Nat.mul_le_mul_right D hw
    by_cases he : c = 0
    · rw [if_pos he, decide_eq_true_eq] at hc
      by_contra bad
      have hv := gain_lower hm ha hb hab hpos hd bad
      exact hc.2.not_ge ((Nat.pow_le_pow_right (by decide)
        (gain_mono (Nat.sub_le_sub_right hl 1))).trans (hv.trans hu))
    · rw [if_neg he, Bool.and_eq_true, decide_eq_true_eq] at hc
      apply ih _ hc.2.2
      have hh : top m a b < c * (m - 1) := by
        by_contra! hf
        have hv := chord_lower (by omega) ha hab hpos hd hf
        exact hc.2.1.not_ge ((Nat.pow_le_pow_right (Nat.pos_of_ne_zero he)
          (Nat.sub_le_sub_right hl 1)).trans (hv.trans hu))
      exact Nat.le_sub_one_of_lt (hh.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hr 1)))

def initial (l r : ℕ) : ℕ :=
  if 128 ≤ l then 64 * (r - 1) - 1 else r ^ 2

def spanOK (l r P : ℕ) (rows : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (0 < P) && allFactors r P &&
    chain l r (P * 2 ^ (r / 64)) (initial l r) rows

theorem span_sound {l r P m : ℕ} {rows : List (ℕ × ℕ × ℕ)}
    (h4 : 4 ≤ l) (hl : l ≤ m) (hr : m ≤ r) (h : spanOK l r P rows = true) : Resolves m := by
  intro a b S ha hb hab hS hw hs ht
  rw [spanOK, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc := window_cert hr h.1.1 h.1.2
  apply chain_sound (h4.trans hl) hl hr ha hb hab hS (hw.trans hc) hs _ h.2
  unfold initial
  split
  · have hh := first_cut (by omega) ha hab hS hw hs ht
    omega
  · exact ht.trans (Nat.pow_le_pow_left hr _)

end Steps.Cert
