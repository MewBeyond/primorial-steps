import Steps.LargeSquares

/-! A repeated cofactor is detected by a short difference of squares. -/

namespace Steps

open Nat Finset

/-- For a repeat above its first root, q b = (x+z)(x-z) with t q < m.
Moreover t is smaller than b, so its residue class determines it. -/
theorem repeat_data {m a b t i x : ℕ} (hb : 0 < b) (hab : a.Coprime b)
    (hi : i < m) (hx : m < x) (he : a + i * b = t * x ^ 2)
    (hz : anchor a b t < x) :
    t < b ∧ ∃ q : ℕ, 0 < q ∧ t * q < m ∧
      (x + anchor a b t) * (x - anchor a b t) = q * b := by
  let z := anchor a b t
  obtain ⟨_, j, hj⟩ := anchor_spec he
  have hc := (Nat.coprime_add_mul_right_left a b i).mpr hab
  rw [he] at hc
  have hct := Nat.Coprime.coprime_dvd_left (dvd_mul_right t (x ^ 2)) hc
  have hm : t * z ^ 2 ≡ t * x ^ 2 [MOD b] := by
    rw [← he, show t * z ^ 2 = _ from hj.symm]
    exact (show (a + j * b) % b = (a + i * b) % b by
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right])
  have hd := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hz.le 2)).mp
    (Nat.ModEq.cancel_left_of_coprime hct.symm.gcd_eq_one hm)
  obtain ⟨q, hq⟩ := hd
  have hl : m < x ^ 2 - z ^ 2 := by
    rw [Nat.sq_sub_sq]
    have hpos : 0 < x - z := by dsimp [z]; omega
    exact lt_of_lt_of_le (by omega : m < x + z) (Nat.le_mul_of_pos_right _ hpos)
  have hprod : t * (x ^ 2 - z ^ 2) < m * b := by
    rw [Nat.mul_sub_left_distrib, ← he, show t * z ^ 2 = _ from hj.symm]
    exact lt_of_le_of_lt (by omega : a + i * b - (a + j * b) ≤ i * b)
      (Nat.mul_lt_mul_of_pos_right hi hb)
  have ht' : t < b := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    rw [mul_comm m t]
    exact (Nat.mul_le_mul_left t hl.le).trans_lt hprod
  have hql : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ (show 0 < x ^ 2 - z ^ 2 by omega))
  refine ⟨ht', q, hql, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := b)
    rw [mul_assoc, mul_comm q, ← hq]
    exact hprod
  · rw [← Nat.sq_sub_sq, hq, mul_comm]

/-- Equality of the quotient and of a divisor recovers both roots and the index. -/
theorem repeat_unique {a b t v q i j x y z w : ℕ} (hb : 0 < b) (hab : a.Coprime b)
    (ht : t < b) (hv : v < b) (hix : a + i * b = t * x ^ 2) (hjy : a + j * b = v * y ^ 2)
    (hz : z < x) (hw : w < y) (he : x - z = y - w)
    (hu : (x + z) * (x - z) = q * b) (hu' : (y + w) * (y - w) = q * b) : i = j := by
  rw [← he] at hu'
  have hp := Nat.eq_of_mul_eq_mul_right (by omega : 0 < x - z) (hu.trans hu'.symm)
  have h : x = y := by omega
  subst y
  have hc := (Nat.coprime_add_mul_right_left a b i).mpr hab
  rw [hix] at hc
  have hcx : (x ^ 2).Coprime b := Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) hc
  have hmod : x ^ 2 * t ≡ x ^ 2 * v [MOD b] := by
    rw [mul_comm (x ^ 2), mul_comm (x ^ 2), ← hix, ← hjy]
    exact (show (a + i * b) % b = (a + j * b) % b by
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right])
  have ht' : t % b = v % b := Nat.ModEq.cancel_left_of_coprime hcx.symm.gcd_eq_one hmod
  rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hv] at ht'
  rw [ht', ← hjy] at hix
  exact Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel hix)

end Steps
