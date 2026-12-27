import Steps.Slopes
import Steps.Thirds
import Steps.Tail
import Steps.Wide

/-! Only an odd progression can survive throughout the second window. -/

namespace Steps

open Nat

set_option exponentiation.threshold 4096

def secondWindow (m : ℕ) := primorial (2 * m) * 2 ^ (m / 256)

theorem second_size {m : ℕ} (hm : 2 ^ 33 ≤ m) (ht : PrimeTest m) :
    secondWindow m ^ 1000 ≤ 2 ^ (2890 * m + m / 256 * 1000) := by
  rw [secondWindow, mul_pow, ← pow_mul, pow_add]
  exact Nat.mul_le_mul_right _ (double_bound hm ht)

theorem second_upper {m : ℕ} (hm : 2 ^ 33 ≤ m) (ht : PrimeTest m) :
    secondWindow m ≤ 16 ^ m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 1000 ≠ 0)).mp
  refine (second_size hm ht).trans ?_
  rw [show 16 = 2 ^ 4 by decide, ← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma third_lower {m a M : ℕ} (hm : 2 ^ 33 ≤ m) (ht : PrimeTest m)
    (ha : 0 < a) (hu : a ≤ m) (hab : a.Coprime 3)
    (hM : 0 < M) (hd : ∀ i < m, a + i * 3 ∣ M) : Big m M := by
  have hn : ¬3 ∣ a := Nat.prime_three.coprime_iff_not_dvd.mp hab.symm
  let r := a % 3
  let s := 3 - r
  have hr : r = 1 ∨ r = 2 := by dsimp [r]; omega
  have hs : (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1) := by dsimp [s]; omega
  have hh := Nat.le_of_dvd hM (third_cover ha hu hd rfl hs)
  have hc := Nat.mul_le_mul (ht r hr).2.1 (ht s (by omega)).2.2
  rw [← pow_add, ← mul_pow] at hc
  have hh' := Nat.pow_le_pow_left (hc.trans (Nat.pow_le_pow_left hh 500)) 2
  rw [← pow_mul, ← pow_mul] at hh'
  exact (Nat.pow_le_pow_right (by decide) (by omega : 2899 * m ≤
    (360 * (3 * m - 2) + 360 * ((3 * m - 2) / 2)) * 2)).trans hh'

lemma small_second_carrier {m a b S B : ℕ} (hm : 2 ^ 33 ≤ m) (hp : PrimeTest m)
    (ha : 0 < a) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ secondWindow m) (hB : 0 < B)
    (hu : B ≤ 4 ^ (top m a b).sqrt) (hd : ∀ i < m, a + i * b ∣ S * B ^ 2)
    (ht : top m a b ≤ m ^ 2) : ¬Big m (S * B ^ 2) := by
  let R := (top m a b).sqrt
  have hl : R ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [sq R]
    exact (Nat.sqrt_le _).trans ht
  have cost : (S * B ^ 2) ^ 1000 ≤ 2 ^ (2890 * m + m / 256 * 1000 + 4000 * R) := by
    rw [mul_pow, pow_add 2 _ (4000 * R)]
    refine Nat.mul_le_mul ((Nat.pow_le_pow_left hw _).trans (second_size hm hp)) ?_
    refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hu 2) 1000).trans ?_
    rw [show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_mul]
    change 2 ^ (2 * (R * (2 * 1000))) ≤ 2 ^ (4000 * R)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : top m a b < 128 * (m - 1) := by
    by_contra! h
    have hpos : 0 < S * B ^ 2 := Nat.mul_pos hS (Nat.pow_pos hB)
    have ht' := (Nat.pow_le_pow_left (chord_lower (by omega) ha hab hpos hd h) 1000).trans cost
    rw [show 128 = 2 ^ 7 by decide, ← pow_mul, ← pow_mul] at ht'
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht'
    omega
  have hd' : R * 1024 ≤ m := bound_root hc (by norm_num; omega)
  intro h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le_trans h cost)
  omega

def HeightRange (m H : ℕ) : Prop :=
  H ≤ m ^ 2 ∨ (∃ L : ℕ, 0 < L ∧ 2 ^ (192 * L) ≤ m ∧ H ≤ L ^ 2 * m ^ 3) ∨ Wide m

theorem second_rigidity {m a b S : ℕ} (hm : 2 ^ 33 ≤ m) (hp : PrimeTest m)
    (ha : 0 < a) (hb : 2 ≤ b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ secondWindow m) (hs : Covers m a b S)
    (hr : HeightRange m (top m a b)) : b = 2 ∧ a ≤ m := by
  have hu := hw.trans (second_upper hm hp)
  have ht : top m a b ≤ m ^ 2 := by
    rcases hr with h | ⟨L, hL, hl, h⟩ | h
    · exact h
    · exact logarithmic_cap hL hl ha (by omega) hab hS hu hs h
    · exact wide_height hm h ha (by omega) hab hS hu hs
  obtain ⟨B, hB, hsize, hv⟩ := small_carrier (top m a b).sqrt
  have hd := square_carrier (by omega) ha hab hs ht hv
  have hn := small_second_carrier hm hp ha hab hS hw hB hsize hd ht
  have hpos : 0 < S * B ^ 2 := Nat.mul_pos hS (Nat.pow_pos hB)
  have hl := slope_options (n := m - 1) (by omega) ha hb hab hpos
    (fun i hi => hd i (by omega)) (by rw [Nat.sub_add_cancel (show 1 ≤ m by omega)]; exact hn)
  refine ⟨?_, by omega⟩
  rcases hl.1 with h | h
  · exact h
  subst b
  exact (hn (third_lower hm hp ha (by omega) hab hpos hd)).elim

end Steps
