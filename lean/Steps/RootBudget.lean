import Steps.RootCount
import Steps.DivisorEstimate

/-! A quantitative cubic range, including the square of a logarithm. -/

namespace Steps

open Nat Finset

theorem scale_bound {L m : ℕ} (hL : 0 < L) (hm : 2 ^ (192 * L) ≤ m) :
    2 ^ 160 * L ^ 4 ≤ m := by
  have h : L ≤ 2 ^ L := (Nat.lt_two_pow_self).le
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 4)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega : 160 + L * 4 ≤ 192 * L)).trans hm

private lemma step_bound {m a b L : ℕ} (hm : 2 ≤ m) (ht : top m a b ≤ L ^ 2 * m ^ 3) :
    b ≤ 2 * L ^ 2 * m ^ 2 := by
  have hd : (m - 1) * b ≤ L ^ 2 * m ^ 3 := le_trans (Nat.le_add_left _ _) ht
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m)
  calc
    _ ≤ 2 * (m - 1) * b := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 * (L ^ 2 * m ^ 3) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hd
    _ = _ := by ring

theorem divisor_slot {m b L w : ℕ} (hs : 2 ^ 160 * L ^ 4 ≤ m)
    (hb : 0 < b) (hb' : b ≤ 2 * L ^ 2 * m ^ 2) (hw : 0 < w) (hw' : w ≤ m.sqrt) :
    32 * (w * b).divisors.card ≤ m.sqrt := by
  apply Nat.le_sqrt.mpr
  rw [← sq]
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  rw [pow_right_comm, mul_pow]
  have hu : 32 ^ 6 * (w * b).divisors.card ^ 6 ≤ 2 ^ 79 * w * b := by
    refine (Nat.mul_le_mul_left (32 ^ 6) (divisor_six (Nat.mul_pos hw hb))).trans ?_
    exact le_of_eq (by ring)
  calc
    _ ≤ (2 ^ 79 * w * (2 * L ^ 2 * m ^ 2)) ^ 2 :=
      Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_left _ hb')) _
    _ = (2 ^ 160 * L ^ 4) * (w * w) * m ^ 4 := by ring
    _ ≤ m * m * m ^ 4 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul hs (Nat.le_sqrt.mp hw'))
    _ = _ := by ring

theorem sparse_roots {m a b L : ℕ} (hL : 0 < L) (hm : 2 ^ (192 * L) ≤ m)
    (hb : 0 < b) (hab : a.Coprime b) (ht : top m a b ≤ L ^ 2 * m ^ 3) :
    8 * (largeRoots m (4 * L * m) a b).card ≤ m := by
  have hs := scale_bound hL hm
  have hm' : 2 ≤ m := le_trans (by decide : 2 ≤ 2 ^ 1)
    ((Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ 192 * L)).trans hm)
  have hm0 : 0 < m := by omega
  have hb' := step_bound hm' ht
  have hR : m ≤ 4 * L * m := Nat.le_mul_of_pos_left _ (by omega)
  have hq : 16 * (top m a b / (4 * L * m) ^ 2) ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (4 * L * m) ^ 2)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ ((Nat.div_mul_le_self _ _).trans ht)).trans ?_
    exact le_of_eq (by ring)
  have hc : 32 * b.divisors.card ≤ m.sqrt := by
    simpa using divisor_slot hs hb hb' (by decide : 0 < 1) (Nat.le_sqrt.mpr (by omega))
  have hv : 32 * (m.sqrt * b.divisors.card) ≤ m := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ hc).trans (Nat.sqrt_le m)
  have hw : 32 * (∑ q ∈ range m.sqrt, ((q + 1) * b).divisors.card) ≤ m := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (g := fun _ => m.sqrt) ?_) ?_
    · intro q hq
      exact divisor_slot hs hb hb' (by omega) (mem_range.mp hq)
    · rw [Finset.sum_const, card_range, smul_eq_mul]
      exact Nat.sqrt_le m
  have := large_root_bound hm0 hR hb hab
  omega

end Steps
