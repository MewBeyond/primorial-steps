import Steps.LargeSquares
import Steps.Reduction
import Steps.Threshold

/-! A divisor-sensitive unconditional extension beyond the quadratic range. -/

namespace Steps

open Nat Finset
open scoped Classical

lemma cubic_size {m S B H : ℕ} (hm : 2 ^ 60 ≤ m) (hw : S ≤ window m)
    (hb : B ≤ 4 ^ m) (ht : H ≤ m ^ 3) {e : ℕ} (he : 4 * e ≤ m) :
    S * B ^ 6 * H ^ e < m ^ (m - 1) := by
  have hu : S * B ^ 6 ≤ 2 ^ (14 * m) := by
    refine (Nat.mul_le_mul (hw.trans (window_upper (by omega))) (Nat.pow_le_pow_left hb 6)).trans ?_
    rw [show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply lt_of_not_ge
  intro hn
  have hv := Nat.pow_le_pow_left (hn.trans
    (Nat.mul_le_mul hu (Nat.pow_le_pow_left ht e))) 60
  have hh : (2 ^ (14 * m)) ^ 60 ≤ m ^ (14 * m) := by
    rw [← pow_mul, mul_comm _ 60, pow_mul]
    exact Nat.pow_le_pow_left hm _
  rw [mul_pow] at hv
  have hg := hv.trans (Nat.mul_le_mul_right _ hh)
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add] at hg
  have := (Nat.pow_le_pow_iff_right (show 1 < m by omega)).mp hg
  omega

theorem cubic_rigidity {m a b S : ℕ} (hm : 2 ^ 60 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ window m) (hs : Covers m a b S)
    (h : 4 * b.divisors.card * top m a b ≤ m ^ 3) : b = 1 ∧ a ≤ m := by
  let H := top m a b
  let E := exceptional m a b
  have hd : 0 < b.divisors.card :=
    card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hb.ne'⟩⟩
  have ht : H ≤ m ^ 3 := (Nat.le_mul_of_pos_left _ (by omega)).trans h
  have he : 4 * E.card ≤ m := by
    have hc := exceptional_bound (m := m) (by omega) hb hab
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < m ^ 2)
    calc
      _ ≤ 4 * (H / m ^ 2 * b.divisors.card) * m ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
      _ = 4 * b.divisors.card * (H / m ^ 2 * m ^ 2) := by ring
      _ ≤ 4 * b.divisors.card * H := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ m ^ 3 := h
      _ = _ := by ring
  obtain ⟨B, hB, hu, hv⟩ := small_carrier m
  let Z := ∏ i ∈ E, (a + i * b)
  have hz : 0 < Z := prod_pos (fun i _ => by omega)
  have hZ : Z ≤ H ^ E.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun _ hi => term_le (mem_range.mp (mem_filter.mp hi).1))
  have hsml := (Nat.mul_le_mul_left (S * B ^ 6) hZ).trans_lt (cubic_size hm hw hu ht he)
  have hpos := Nat.mul_pos (Nat.mul_pos hS (Nat.pow_pos hB : 0 < B ^ 6)) hz
  apply low_rigidity (by omega) ha hb hab hS hw hs
  by_contra! hh
  have hc : m * (m - 1) ≤ top m a b :=
    (Nat.mul_le_mul_left m (Nat.sub_le _ _)).trans (by rw [← sq]; exact hh.le)
  exact hsml.not_ge (chord_lower (by omega) ha hab hpos (cubic_carrier ha hv hs ht) hc)

def DivisorCap (m N d : ℕ) : Prop :=
  let b := d / N.gcd d
  4 * b.divisors.card * top m (N / N.gcd d) b ≤ m ^ 3

theorem divisor_band {k m N d : ℕ} (hk : 2 ≤ k) (hm : 2 ^ 60 ≤ m)
    (hn : 0 < N) (hd : 0 < d) (hw : d ≤ window m ^ k) (ht : DivisorCap m N d) :
    Progression k m N d ↔ Normal k m N d := by
  apply assemble hk (by omega) hn hd hw
  intro a b S ha hb hab hS hsw hs e f
  exact cubic_rigidity hm ha hb hab hS hsw hs (by rw [e, f]; exact ht)

end Steps
