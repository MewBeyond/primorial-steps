import Steps.Reflection

/-! Numerical separation of the slopes by exact power comparisons. -/

namespace Steps

open Nat

set_option exponentiation.threshold 4096

def Big (m M : ℕ) := 2 ^ (2899 * m) ≤ M ^ 1000

private lemma scale_power {b c w : ℕ} (h : 2 ^ c ≤ b ^ w) (n : ℕ) :
    2 ^ (c * n) ≤ (b ^ n) ^ w := by
  rw [pow_mul, pow_right_comm b]
  exact Nat.pow_le_pow_left h _

private lemma base_case {b c n M : ℕ} (h : 2 ^ c ≤ b ^ 1000) (hM : b ^ n ≤ M)
    (he : 2899 * (n + 1) ≤ c * n) : Big (n + 1) M :=
  (Nat.pow_le_pow_right (by decide) he).trans
    ((scale_power h n).trans (Nat.pow_le_pow_left hM 1000))

private theorem mixed_case {b p c d n j M : ℕ} (h : 2 ^ c ≤ b ^ 1000) (h' : 2 ^ d ≤ p ^ 1000)
    (hM : b ^ n * p ^ j ≤ M) (he : 2899 * (n + 1) ≤ c * n + d * j) : Big (n + 1) M := by
  unfold Big
  refine (Nat.pow_le_pow_right (by decide) he).trans ?_
  rw [pow_add]
  refine (Nat.mul_le_mul (scale_power h n) (scale_power h' j)).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left hM _

private lemma even_case {M n : ℕ} (hn : 2 ^ 33 ≤ n + 1)
    (h : 4 ^ n * 2 ^ layers n 2 ≤ M) : Big (n + 1) M := by
  apply mixed_case (by decide : 2 ^ 2000 ≤ 4 ^ 1000) (le_rfl : 2 ^ 1000 ≤ 2 ^ 1000) h
  have hl : n + layers n 2 = gain n := by simp [layers, gain, add_assoc]
  have := gain_lb n
  omega

private lemma layer_lower (n p : ℕ) (hp : 0 < p) : n < p * (n / p) + p := by
  have := Nat.div_add_mod n p
  have := Nat.mod_lt n hp
  omega

private lemma five_case {M n : ℕ} (hn : 2 ^ 33 ≤ n + 1)
    (h : 5 ^ n * 5 ^ layers n 5 ≤ M) : Big (n + 1) M := by
  rw [← pow_add] at h
  refine (Nat.pow_le_pow_right (by decide) ?_).trans
    ((scale_power (by decide +kernel : 2 ^ 2320 ≤ 5 ^ 1000) (n + layers n 5)).trans
      (Nat.pow_le_pow_left h 1000))
  have hL : layers n 5 = n / 5 + n / 25 + n / 125 + n / 625 + n / 3125 := rfl
  rw [hL]
  linarith only [hn, layer_lower n 5 (by decide),
    layer_lower n 25 (by decide),
    layer_lower n 125 (by decide),
    layer_lower n 625 (by decide),
    layer_lower n 3125 (by decide)]

private lemma seven_case {M n : ℕ} (hn : 2 ^ 33 ≤ n + 1)
    (h : 7 ^ n * 7 ^ layers n 7 ≤ M) : Big (n + 1) M := by
  apply mixed_case (by decide +kernel : 2 ^ 2750 ≤ 7 ^ 1000) (by decide +kernel : 2 ^ 2750 ≤ 7 ^ 1000) h
  have hL : layers n 7 = n / 7 + n / 49 + n / 343 + n / 2401 + n / 16807 := rfl
  rw [hL]
  linarith only [hn, layer_lower n 7 (by decide),
    Nat.zero_le (n / 49),
    Nat.zero_le (n / 343),
    Nat.zero_le (n / 2401),
    Nat.zero_le (n / 16807)]

private lemma three_case {M n : ℕ} (hn : 2 ^ 33 ≤ n + 1)
    (h : 5 ^ n * 3 ^ layers n 3 ≤ M) : Big (n + 1) M := by
  apply mixed_case (by decide +kernel : 2 ^ 2320 ≤ 5 ^ 1000) (by decide : 2 ^ 1500 ≤ 3 ^ 1000) h
  have hL : layers n 3 = n / 3 + n / 9 + n / 27 + n / 81 + n / 243 := rfl
  rw [hL]
  linarith only [hn, layer_lower n 3 (by decide),
    layer_lower n 9 (by decide),
    Nat.zero_le (n / 27),
    Nat.zero_le (n / 81),
    Nat.zero_le (n / 243)]

/-- Below this bound only reduced slopes two or three with small start remain. -/
theorem slope_options {n a b M : ℕ} (hn : 2 ^ 33 ≤ n + 1)
    (ha : 0 < a) (hb : 2 ≤ b) (hab : a.Coprime b)
    (hM : 0 < M) (hd : ∀ i < n + 1, a + i * b ∣ M)
    (hs : ¬Big (n + 1) M) : (b = 2 ∨ b = 3) ∧ a ≤ n := by
  have he (hb4 : 4 ≤ b) (h2 : 2 ∣ b) : False := by
    apply hs
    apply even_case hn
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb4 n)).trans
      (slope_factor ha hab hM hd Nat.prime_two h2)
  have h8 : b < 8 := by
    by_contra! hh
    have h := slope_lower ha hab hM hd (one_dvd _) (fun _ => Nat.coprime_one_left _)
    rw [mul_one] at h
    exact hs (base_case (by decide : 2 ^ 3000 ≤ 8 ^ 1000)
      ((Nat.pow_le_pow_left hh n).trans h) (by omega))
  have h2 : b = 2 ∨ b = 3 := by
    by_contra h
    rcases (by omega : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with rfl | rfl | rfl | rfl
    · exact he le_rfl (by decide)
    · exact hs (five_case hn (slope_factor ha hab hM hd Nat.prime_five (dvd_refl _)))
    · exact he (by decide) (by decide)
    · exact hs (seven_case hn (slope_factor ha hab hM hd Nat.prime_seven (dvd_refl _)))
  refine ⟨h2, ?_⟩
  by_contra! hh
  rcases h2 with rfl | rfl
  · exact hs (even_case hn (reflected_factor hh hab hM hd Nat.prime_two))
  · exact hs (three_case hn (reflected_factor hh hab hM hd Nat.prime_three))

end Steps
