import Steps.RootTable

/-! Realising a prescribed multiplier by one polynomial value. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial

variable {f : ℤ[X]} {k : ℕ}

lemma null_square {q L : ℤ} (hd : q ∣ L) (z : ℤ) : q*L ∣ (L*z)^2 := by
  rw [mul_pow,sq L]
  exact dvd_mul_of_dvd_left (mul_dvd_mul_right hd L) _

lemma tune {q L z t : ℤ} (hd : q ∣ L) (hc : f.eval 0 = 1)
    (hz : k*(derivative f).eval 0*z ≡ -t [ZMOD q]) :
    (f.eval (L*z))^k*(1+t*L) ≡ 1 [ZMOD q*L] := by
  have h := linearize f 0 (null_square hd z)
  rw [zero_add,hc,mul_assoc L] at h
  have h' := (h.pow k).trans (at_one k (null_square hd _))
  have e := (hz.mul_right' (c := L)).add_left 1
  rw [show ↑k*(L*(z*eval 0 (derivative f))) =
    ↑k*eval 0 (derivative f)*z*L by ring] at h'
  refine ((h'.trans e).mul_right (1+t*L)).trans ?_
  rw [Int.modEq_iff_dvd,show 1-(1+ -t*L)*(1+t*L) = (L*t)^2 by ring]
  exact null_square hd t

lemma multiplier {q L : ℕ} (hq : 0 < q) (hl : 0 < L) (hd : q ∣ L)
    (hc : f.eval 0 = 1) (hg : IsCoprime (k*(derivative f).eval 0) (q:ℤ)) (t : ℕ) :
    ∃ b : ℕ, q*L ≤ b ∧ b < 2*(q*L) ∧
      (f.eval (b:ℤ))^k*(1+t*(L:ℤ)) ≡ 1 [ZMOD (q:ℤ)*L] := by
  obtain ⟨a,ha,he⟩ := solve_linear hq hg (-(t:ℤ))
  have hh : (↑(q+a) : ℤ) ≡ a [ZMOD (q:ℤ)] := by
    rw [Nat.cast_add]
    simp
  refine ⟨L*(q+a),?_,?_,?_⟩
  · rw [mul_comm q]
    exact Nat.mul_le_mul_left L (by omega)
  · rw [← mul_assoc,mul_comm (2*q)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hl
  rw [Nat.cast_mul]
  exact tune (Int.natCast_dvd_natCast.mpr hd) hc ((hh.mul_left _).trans he)

end Steps.Grid
