import Steps.Basic
import Mathlib.NumberTheory.Divisors

/-! Large squares in a short primitive progression. -/

namespace Steps

open Nat Finset

/-- The least root for a cofactor. No primality restriction is needed. -/
noncomputable def anchor (a b t : ℕ) : ℕ := by
  classical
  exact if h : ∃ x i : ℕ, a + i * b = t * x ^ 2 then Nat.find h else 0

lemma anchor_spec {a b t i x : ℕ} (h : a + i * b = t * x ^ 2) :
    anchor a b t ≤ x ∧ ∃ j : ℕ, a + j * b = t * anchor a b t ^ 2 := by
  classical
  have ht : ∃ z j : ℕ, a + j * b = t * z ^ 2 := ⟨x, i, h⟩
  rw [anchor, dif_pos ht]
  exact ⟨Nat.find_min' ht ⟨i, h⟩, Nat.find_spec ht⟩

/-- Split b between the two linear factors of a difference of squares. -/
private lemma split_divisor {b x y : ℕ} (hb : 0 < b) (hd : b ∣ x * y) :
    b / b.gcd x ∣ y := by
  have hg := Nat.gcd_pos_of_pos_left x hb
  have h := Nat.coprime_div_gcd_div_gcd hg
  apply h.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact hd

noncomputable def key (a b t x : ℕ) : ℕ := b.gcd (x + anchor a b t)

private lemma key_data {a b t i x : ℕ} (hb : 0 < b) (hab : a.Coprime b)
    (h : a + i * b = t * x ^ 2) :
    let z := anchor a b t
    let u := key a b t x
    u ∣ b ∧ u ∣ x + z ∧ (b / u) ∣ x - z ∧ u.gcd (b / u) ∣ 2 := by
  let z := anchor a b t
  let u := key a b t x
  let v := b / u
  have hcop := (Nat.coprime_add_mul_right_left a b i).mpr hab
  rw [h] at hcop
  have ht : t.Coprime b := Nat.Coprime.coprime_dvd_left (dvd_mul_right _ _) hcop
  have hx : x.Coprime b := Nat.Coprime.coprime_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _) hcop
  obtain ⟨hz, j, hj⟩ := anchor_spec h
  have he : t * z ^ 2 ≡ t * x ^ 2 [MOD b] := by
    rw [← h, show t * z ^ 2 = _ from hj.symm]
    exact (show (a + j * b) % b = (a + i * b) % b by
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right])
  have hd := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hz 2)).mp
    (Nat.ModEq.cancel_left_of_coprime ht.symm.gcd_eq_one he)
  rw [Nat.sq_sub_sq] at hd
  have hu : u ∣ b := Nat.gcd_dvd_left _ _
  have hu' : u ∣ x + z := Nat.gcd_dvd_right _ _
  have hv : v ∣ x - z := split_divisor hb hd
  refine ⟨hu, hu', hv, ?_⟩
  have hc := Nat.Coprime.coprime_dvd_left (dvd_trans (Nat.gcd_dvd_left u v) hu) hx.symm
  have hg := dvd_add (dvd_trans (Nat.gcd_dvd_left u v) hu')
    (dvd_trans (Nat.gcd_dvd_right u v) hv)
  rw [show x + z + (x - z) = 2 * x by dsimp [z]; omega] at hg
  exact hc.dvd_of_dvd_mul_right hg

lemma key_space {a b t i j x y : ℕ} (hb : 0 < b) (hab : a.Coprime b)
    (hi : a + i * b = t * x ^ 2) (hj : a + j * b = t * y ^ 2)
    (he : key a b t x = key a b t y) (hxy : x < y) : b ≤ 2 * (y - x) := by
  let u := key a b t x
  let z := anchor a b t
  let v := b / u
  have hx := key_data hb hab hi
  have hy := key_data hb hab hj
  dsimp only at hx hy
  rw [← he] at hy
  have hu : u ∣ y - x := by
    have h := Nat.dvd_sub hy.2.1 hx.2.1
    rwa [Nat.add_sub_add_right] at h
  have hv : v ∣ y - x := by
    have h := Nat.dvd_sub hy.2.2.1 hx.2.2.1
    have hz := (anchor_spec hi).1
    rwa [show y - anchor a b t - (x - anchor a b t) = y - x by omega] at h
  have hd := Nat.mul_dvd_mul hx.2.2.2 (Nat.lcm_dvd hu hv)
  change u.gcd v * u.lcm v ∣ _ at hd
  rw [Nat.gcd_mul_lcm, show u * v = b from Nat.mul_div_cancel' hx.1] at hd
  exact Nat.le_of_dvd (by omega) hd

/-- For a given cofactor, two large roots with the same key give the same slot. -/
theorem key_unique {a b m t i j x y : ℕ} (hb : 0 < b) (hab : a.Coprime b)
    (ht : 0 < t) (hix : a + i * b = t * x ^ 2) (hjy : a + j * b = t * y ^ 2)
    (hi : i < m) (hj : j < m) (hx : m < x) (hy : m < y)
    (he : key a b t x = key a b t y) : i = j := by
  have aux {i j x y : ℕ} (h : x < y) (hi : a + i * b = t * x ^ 2)
      (hj : a + j * b = t * y ^ 2) (hl : j < m) (hx : m < x)
      (he : key a b t x = key a b t y) : False := by
    have hs := key_space hb hab hi hj he h
    have hw : m * b ≤ j * b := by
      calc
        _ ≤ m * (2 * (y - x)) := Nat.mul_le_mul_left _ hs
        _ = (m * 2) * (y - x) := (mul_assoc _ _ _).symm
        _ ≤ (y + x) * (y - x) := Nat.mul_le_mul_right _ (by omega)
        _ = y ^ 2 - x ^ 2 := (Nat.sq_sub_sq _ _).symm
        _ ≤ t * (y ^ 2 - x ^ 2) := Nat.le_mul_of_pos_left _ ht
        _ ≤ j * b := by rw [Nat.mul_sub_left_distrib, ← hi, ← hj]; omega
    exact (Nat.mul_lt_mul_of_pos_right hl hb).not_ge hw
  rcases lt_trichotomy x y with h | h | h
  · exact (aux h hix hjy hj hx he).elim
  · rw [h, ← hjy] at hix
    exact Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel hix)
  · exact (aux h hjy hix hi hy he.symm).elim

end Steps
