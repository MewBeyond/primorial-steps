import Steps.ReturnMismatch

/-! The longer side of the rectangle absorbs the entire count of possible large primes. -/

namespace Steps.Returns

open Finset Filter Steps.Sieve
open scoped Classical BigOperators

noncomputable section

variable {m n p q s t X Y U V H D i j r : ℕ} {c δ : ℝ}

open Real
variable {a b : ℕ}

def trials (Y : ℕ) := 4^(4*Y)

def ceiling (X Y : ℕ) := X+stride Y*trials Y

lemma step_max (Y : ℕ) : stride Y ≤ (4^Y)^2 := Nat.pow_le_pow_left (primorial_le_4_pow _) _

lemma test_max (Y : ℕ) : stride Y*trials Y ≤ 4^(6*Y) := by
  refine (Nat.mul_le_mul_right _ (step_max Y)).trans_eq ?_
  unfold trials
  rw [← pow_mul,← pow_add]
  congr 1
  omega

lemma price_log (Y : ℕ) : (Y:ℝ)*log Y ≤ ((4^Y:ℕ):ℝ) := by
  by_cases h : Y = 0
  · simp [h]
  have ht : Y^2 ≤ (4:ℕ)^Y := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=Y)).le 2).trans_eq ?_
    rw [← pow_mul,mul_comm Y,pow_mul]
    rfl
  exact (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg (α:=ℝ) Y))
    (Nat.cast_nonneg _)).trans (by rw [← pow_two];exact_mod_cast ht)

lemma end_price {M : ℕ} (hX : X ≤ M) (hH : trials Y ≤ M) :
    (ceiling X Y).sqrt * (4^Y) ≤ 2*M := by
  let B := (4:ℕ)^Y
  have hq : B^4 ≤ M := by
    unfold B
    rw [← pow_mul,mul_comm Y]
    exact hH
  have hb : 0 < B := by unfold B;positivity
  have hl : B^2 ≤ M := (Nat.pow_le_pow_right hb (by decide : 2 ≤ 4)).trans hq
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,pow_two (ceiling X Y).sqrt]
  calc
    _ ≤ ceiling X Y * B^2 := Nat.mul_le_mul_right _ (Nat.sqrt_le _)
    _ = X*B^2+stride Y*B^2*trials Y := by unfold ceiling;ring
    _ ≤ M*M+(B^2*B^2)*M := Nat.add_le_add (Nat.mul_le_mul hX hl)
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (step_max Y)) hH)
    _ ≤ M*M+M*M := Nat.add_le_add_left (Nat.mul_le_mul_right _
      (by rw [← pow_add];exact hq)) _
    _ ≤ _ := by nlinarith

lemma end_real {M : ℕ} (hy : 512 ≤ Y) (hX : X ≤ M) (hH : trials Y ≤ M) :
    ((ceiling X Y).sqrt:ℝ) ≤ (M:ℝ)*(2/(Y*log Y)) := by
  have hl : 0 < log Y := by linarith [log_scale hy]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (M:ℝ)]
  refine (mul_le_mul_of_nonneg_left (price_log _) (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast end_price hX hH


end

end Steps.Returns
