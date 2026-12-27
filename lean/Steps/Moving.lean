import Steps.PrimeLaw

/-! A uniform lower estimate. The start may depend arbitrarily on the length
    inside the linear height bound. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

open Filter

lemma sum_gain {m a b M : ℕ} {ε : ℝ} (hb : 0 < b) (hc : a.Coprime b) (hM : 0 < M)
    (h : ∀ j ∈ units b,
      (b : ℝ)/j*m + bonus m a j ≤ phi b*mass (part b a j M.primeFactors) + ε*m) :
    (rate b + (if m ≤ a then 1/phi b else 0) - ε)*m ≤ Real.log (M : ℝ) := by
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,rate_identity _ hb,bonus_sum hb,Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const,nsmul_eq_mul] at hsum
  have hu := mul_le_mul_of_nonneg_left (parts_bound hc hM) (phi_pos hb).le
  have hbonus : phi b * ((if m ≤ a then 1/phi b else 0)*(m : ℝ)) =
      (if m ≤ a then (m : ℝ) else 0) := by
    split
    · rw [← mul_assoc,mul_div_cancel₀ _ (phi_pos hb).ne',one_mul]
    simp
  apply le_of_mul_le_mul_left _ (phi_pos hb)
  rw [sub_mul,add_mul,mul_sub,mul_add,hbonus]
  change phi b*(rate b*m) + _ ≤ _ + phi b*(ε*m) at hsum
  linarith only [hsum,hu]

theorem moving_lower {b C : ℕ} (hb : 0 < b) (hP : Law b) (hC : 0 < C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ a M : ℕ, a.Coprime b → top m a b ≤ C*m →
      0 < M → (∀ i < m, a+i*b ∣ M) →
      (rate b + (if m ≤ a then 1/phi b else 0) - ε)*m ≤ Real.log (M : ℝ) := by
  have hη : 0 < ε/4 := by linarith
  filter_upwards [profile_estimate hb hP hC hη,
    eventually_scale hη ((b : ℝ)+1), eventually_ge_atTop 1] with m hp hsmall hm a M hc ht hM hd
  apply sum_gain hb hc hM
  intro j hj
  have hm' := Nat.le_mul_of_pos_left m hC
  have edge₁ : m-1 ≤ edge m a j := (Nat.sub_le _ _).trans (le_max_left _ _)
  have edge₂ : edge m a j ≤ C*m :=
    max_le hm' ((Nat.div_le_self _ _).trans ((Nat.le_add_right _ _).trans ht))
  have h₁ := (abs_le.mp (hp _ hc j hj _ (end_lower hj) (end_le.trans ht))).1
  have h₂ := (abs_le.mp (hp _ hc j hj m (Nat.sub_le _ _) hm')).1
  have h₃ := (abs_le.mp (hp _ hc j hj _ edge₁ edge₂)).2
  have h₄ := mul_le_mul_of_nonneg_left (moving_class hm hb hc hj hM hd) (phi_pos hb).le
  rw [mul_add,mul_add] at h₄
  linarith only [h₁,h₂,h₃,h₄,hsmall,end_gain (a := a) hm hj]

end Steps.Slope
