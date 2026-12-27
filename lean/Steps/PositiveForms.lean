import Steps.CyclicGcd

/-! Positive coordinates of two of the three forms. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

noncomputable def grow (q e a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n+2 => (2*(n+1)+1)*q*grow q e a b (n+1) + gain (n+1)*e^2*grow q e a b n

lemma convert_form {x y z σ : ℤ} {q e a b : ℕ}
    (hd : disc x y z= -(q:ℤ)) (he : (tri x y z)^2 = (e:ℤ)^2)
    (ha : x=σ*a) (hb : 2*x^3*(y-z)=σ*b) (n : ℕ) :
    cyc x y z n=σ*(grow q e a b n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more n h₀ h₁ =>
    rw [cyc,grow,h₁,h₀,hd,he]
    push_cast
    ring

lemma grow_pos {q e a b : ℕ} (he : 0 < e) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < grow q e a b n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more n h₀ _ =>
    rw [grow]
    exact (Nat.mul_pos (Nat.mul_pos (gain_pos (by omega)) (Nat.pow_pos he)) h₀).trans_le
      (Nat.le_add_left _ _)

lemma grow_lower {q e a b u : ℕ} (he : u^3 ≤ 2*e) (ha : u ≤ a) (hb : u^4 ≤ b) (n : ℕ) :
    u^(3*n+1) ≤ grow q e a b n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [grow] using ha
  | one => exact hb
  | more n h₀ _ =>
    have h₁ : 4 ≤ gain (n+1) := by
      have : 1 ≤ (n+1)^2 := Nat.pow_pos (by omega)
      unfold gain
      omega
    rw [grow,show 3*(n+2)+1=3*2+(3*n+1) by omega,pow_add,pow_mul]
    have h₂ := Nat.pow_le_pow_left he 2
    rw [mul_pow] at h₂
    exact (Nat.mul_le_mul (h₂.trans (Nat.mul_le_mul_right _ h₁)) h₀).trans (Nat.le_add_left _ _)

noncomputable def size (n : ℕ) := grow 27 8 2 48 n

lemma size_pos (n : ℕ) : 0 < size n := grow_pos (by decide) (by decide) (by decide) n

end Steps.Spacing.Mark
