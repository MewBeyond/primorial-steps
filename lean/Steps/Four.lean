import Steps.ABC

/-! The third finite difference and a height estimate for the last four terms. -/

namespace Steps.Four

open Nat Finset

set_option exponentiation.threshold 4096

def A (x y : ℕ) : ℕ := x * (x + 2 * y) ^ 3
def B (x y : ℕ) : ℕ := (x + y) ^ 3 * (x + 3 * y)
def F (x y : ℕ) : ℕ := ∏ i ∈ range 4, (x + i * y)

theorem relation (x y : ℕ) : A x y + y ^ 3 * (2 * x + 3 * y) = B x y := by
  unfold A B
  ring

private theorem adjacent {x y : ℕ} (h : x.Coprime y) (i : ℕ) :
    (x + i * y).Coprime (x + (i + 1) * y) := by
  rw [Nat.succ_mul, ← add_assoc]
  exact Nat.coprime_self_add_right.mpr ((Nat.coprime_add_mul_right_left x y i).mpr h)

theorem small_gcd {x y : ℕ} (h : x.Coprime y) : (A x y).gcd (B x y) ∣ 3 := by
  let g := (A x y).gcd (B x y)
  have h₁ : x.Coprime (x + y) := by simpa using adjacent h 0
  have h₂ : (x + y).Coprime (x + 2 * y) := by simpa using adjacent h 1
  have h₃ : (x + 2 * y).Coprime (x + 3 * y) := adjacent h 2
  have hc : ((x + 2 * y) ^ 3).Coprime (B x y) :=
    ((h₂.symm.pow_right 3).mul_right h₃).pow_left 3
  have hga : g ∣ A x y := Nat.gcd_dvd_left _ _
  have hgb : g ∣ B x y := Nat.gcd_dvd_right _ _
  have hx : g ∣ x := (Nat.Coprime.coprime_dvd_right hgb hc).symm.dvd_of_dvd_mul_right hga
  have hz : g ∣ x + 3 * y :=
    (Nat.Coprime.coprime_dvd_left hx (h₁.pow_right 3)).dvd_of_dvd_mul_left hgb
  exact (Nat.Coprime.coprime_dvd_left hx h).dvd_of_dvd_mul_right ((Nat.dvd_add_iff_right hx).mpr hz)

lemma support (x y : ℕ) : A x y * B x y ∣ F x y ^ 3 := by
  have h : F x y = x * (x + y) * (x + 2 * y) * (x + 3 * y) := by
    simp [F, Finset.prod_range_succ]
  use x ^ 2 * (x + 3 * y) ^ 2
  rw [h, A, B]
  ring

/-- A bound for any primitive four-term block. There is no restriction y ≤ x. -/
theorem height {K x y : ℕ} (hf : IntegerABC K) (hx : 0 < x) (hy : 0 < y)
    (h : x.Coprime y) :
    (x + 3 * y) ^ 2044 ≤ 81 ^ 511 * K * (rad (F x y) * (y * (2 * x + 3 * y))) ^ 512 := by
  have hA : 0 < A x y := Nat.mul_pos hx (Nat.pow_pos (by omega))
  have hF : 0 < F x y := prod_pos (fun i _ => by omega)
  have hh := Diff.exact_difference hf hA hF hy (by omega : 0 < 2 * x + 3 * y)
    (support x y) (relation x y)
  have hg := Nat.le_of_dvd (by decide : 0 < 3) (small_gcd h)
  have hb : (x + 3 * y) ^ 4 ≤ 27 * B x y := by
    have hl := Nat.pow_le_pow_left (by omega : x + 3 * y ≤ 3 * (x + y)) 3
    rw [mul_pow] at hl
    rw [pow_succ, B, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hl
  rw [show 2044 = 4 * 511 by decide, pow_mul]
  refine (Nat.pow_le_pow_left hb _).trans ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg _)))).trans ?_
  rw [← mul_assoc, ← mul_pow, ← mul_assoc]
  exact le_rfl

end Steps.Four
