import Steps.Obstruction
import Steps.Carrier

/-! Two reductions of the height followed by the binary obstruction. -/

namespace Steps

open Nat

lemma carrier_bound {m S B r : ℕ} (hw : S ≤ window m) (hu : B ≤ 4 ^ r) :
    (S * B ^ 2) ^ 6 ≤ 2 ^ (11 * m + 55 + m / 64 * 6 + 24 * r) := by
  calc
    _ ≤ (window m * (4 ^ r) ^ 2) ^ 6 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul hw (Nat.pow_le_pow_left hu _)) _
    _ = primorial m ^ 6 * 2 ^ (m / 64 * 6) * 2 ^ (24 * r) := by
      rw [window, mul_pow, mul_pow, show 4 = 2 ^ 2 by decide,
        ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, show 2 * (r * (2 * 6)) = 24 * r by omega]
    _ ≤ 2 ^ (11 * m + 55) * 2 ^ (m / 64 * 6) * 2 ^ (24 * r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (primorial_bound _))
    _ = _ := by rw [← pow_add, ← pow_add]

lemma chord_cut {m a b M r c : ℕ} (hm : 2 ≤ m) (ha : 0 < a) (hab : a.Coprime b)
    (hM : 0 < M) (hd : ∀ i < m, a + i * b ∣ M)
    (hu : M ^ 6 ≤ 2 ^ (11 * m + 55 + m / 64 * 6 + 24 * r))
    (h : 11 * m + 55 + m / 64 * 6 + 24 * r < c * (m - 1) * 6) :
    top m a b < 2 ^ c * (m - 1) := by
  by_contra! hn
  have hi := Nat.pow_le_pow_left (chord_lower hm ha hab hM hd hn) 6
  rw [← pow_mul, ← pow_mul, ← mul_assoc] at hi
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge (hi.trans hu)

theorem first_cut {m a b S : ℕ} (hm : 128 ≤ m)
    (ha : 0 < a) (hab : a.Coprime b) (hS : 0 < S) (hw : S ≤ window m)
    (hs : Covers m a b S) (ht : top m a b ≤ m ^ 2) :
    top m a b < 64 * (m - 1) := by
  obtain ⟨B, hB, hu, hv⟩ := small_carrier (Nat.sqrt (top m a b))
  have hd := square_carrier (by omega) ha hab hs ht hv
  have hl : Nat.sqrt (top m a b) ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [sq (Nat.sqrt _)]
    exact (Nat.sqrt_le _).trans ht
  exact chord_cut (c := 6) (by omega) ha hab (Nat.mul_pos hS (Nat.pow_pos hB)) hd
    (carrier_bound hw hu) (by omega)

lemma bound_root {H m d c : ℕ} (hh : H < c * (m - 1)) (hm : c * d ^ 2 ≤ m) :
    Nat.sqrt H * d ≤ m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow, sq (Nat.sqrt _)]
  calc
    _ ≤ c * m * d ^ 2 := Nat.mul_le_mul_right _
      ((Nat.sqrt_le _).trans (hh.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
    _ = c * d ^ 2 * m := by ring
    _ ≤ _ := by rw [sq m]; exact Nat.mul_le_mul_right _ hm

theorem tail_rigidity {m a b S : ℕ} (hm : 16384 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ window m) (hs : Covers m a b S)
    (ht : top m a b ≤ m ^ 2) : b = 1 ∧ a ≤ m := by
  have hh := first_cut (by omega) ha hab hS hw hs ht
  obtain ⟨B, hB, hu, hv⟩ := small_carrier (Nat.sqrt (top m a b))
  have hd := square_carrier (by omega) ha hab hs ht hv
  have hpos := Nat.mul_pos hS (Nat.pow_pos hB : 0 < B ^ 2)
  have hc := carrier_bound hw hu
  have hr := bound_root (d := 16) hh hm
  have hh' : top m a b < 8 * (m - 1) :=
    chord_cut (c := 3) (by omega) ha hab hpos hd hc (by omega)
  have hr' := bound_root (d := 44) hh' (by omega)
  by_contra bad
  have hl := Nat.pow_le_pow_left (gain_lower (by omega) ha hb hab hpos hd bad) 6
  rw [← pow_mul] at hl
  have hg := gain_lb (m - 1)
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show
    11 * m + 55 + m / 64 * 6 + 24 * Nat.sqrt (top m a b) < gain (m - 1) * 6 by
      omega)).not_ge (hl.trans hc)

end Steps
