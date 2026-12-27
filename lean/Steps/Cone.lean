import Steps.Coefficients

/-! Exact exclusions in the second implementation of the bounded-pair test.
    These statements use the signed mixed product of the two basis vectors. -/

namespace Steps.Quartet

def value (R S T a b : ℤ) : ℤ := R*a^2 + 2*T*a*b - S*b^2

theorem lower_move {R S T M k : ℤ} (h : R*S+T^2 = M) :
    R*(S-2*k*T-k^2*R)+(T+k*R)^2 = M := by
  rw [← h]
  ring

theorem upper_move {R S T M m : ℤ} (h : R*S+T^2 = M) :
    value R S T 1 m * S + (T-m*S)^2 = M := by
  rw [← h]
  unfold value
  ring

theorem interior {R S T M m a b δ : ℤ} (hR : 0 < R) (hS : 0 < S)
    (hM : R*S+T^2 = M) (hm : 0 < m) (hu : 0 < value R S T 1 m)
    (ha : 0 < a) (hb : 0 < b) (hc : b < m*a) (hd : value R S T a b = δ) :
    M < δ^2 ∧ a^2 ≤ 2*δ := by
  let c := m*a-b
  let U := value R S T 1 m
  let V := R+m*T
  have hU : 0 < U := hu
  have hV : 0 < V := by
    dsimp [U,value] at hU
    unfold V
    nlinarith only [hR,hU,mul_pos hS (sq_pos_of_pos hm)]
  have hC : 0 < c := sub_pos.mpr hc
  have hcm : m ≤ b+c := by
    dsimp [c]
    nlinarith only [mul_nonneg hm.le (show 0 ≤ a-1 by omega)]
  have hbc : m ≤ 2*c*b := by
    have h₁ := mul_nonneg hb.le (show 0 ≤ c-1 by omega)
    have h₂ := mul_nonneg hC.le (show 0 ≤ b-1 by omega)
    nlinarith only [hcm,h₁,h₂]
  have he : δ*m^2 = R*c^2 + U*b^2 + 2*c*b*V := by
    rw [← hd]
    unfold U V c value
    ring
  have hv : V^2 = M*m^2 + R*U := by
    rw [← hM]
    unfold V U value
    ring
  have hdv : V < δ*m := by
    apply lt_of_mul_lt_mul_right _ hm.le
    nlinarith only [mul_le_mul_of_nonneg_right hbc hV.le, he, mul_pos hR (sq_pos_of_pos hC),
      mul_pos hU (sq_pos_of_pos hb)]
  constructor
  · apply lt_of_mul_lt_mul_right _ (sq_nonneg m)
    nlinarith only [hv, mul_pos hR hU, pow_lt_pow_left₀ hdv hV.le (by decide : 2 ≠ 0)]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
    have hf : b^2+c^2 ≤ δ*m^2 := by
      nlinarith only [he, mul_nonneg (show 0 ≤ R-1 by omega) (sq_nonneg c),
        mul_nonneg (show 0 ≤ U-1 by omega) (sq_nonneg b), mul_pos (mul_pos
          (mul_pos (show (0 : ℤ) < 2 by decide) hC) hb) hV]
    have hp : a^2*m^2 = (b+c)^2 := by unfold c; ring
    nlinarith only [hp, hf, sq_nonneg (b-c)]

end Steps.Quartet
