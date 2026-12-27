import Steps.ReturnIncidence

/-! If there are many incidences, the set of failures must be large in at least one of two ways. -/

namespace Steps.Returns

open Finset
open scoped Classical BigOperators

noncomputable section

variable {ι α : Type} [DecidableEq α] {A : Finset ι} {E : Finset α} {F : ι → Finset α}
  {L J : ℝ}

lemma moment {T k e : ℝ} (hk : 0 < k) (hL : 0 < L)
    (ht : k*L ≤ T) (h : T^2 ≤ e * (T+k^2*J)) :
    k*L ≤ 2*e ∨ L^2 ≤ 2*e*J := by
  by_cases hx : T ≤ 2*e
  · exact Or.inl (ht.trans hx)
  right
  have hp : 0 < T := (mul_pos hk hL).trans_le ht
  have hh : T^2 ≤ 2*e*(k^2*J) := by
    nlinarith only [h,mul_lt_mul_of_pos_right (lt_of_not_ge hx) hp]
  apply le_of_mul_le_mul_left _ ((show 0 < k^2 by positivity))
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_pos hk hL).le ht _).trans (hh.trans_eq (by ring))

theorem alternatives (ha : 0 < A.card) (h : ∀ i ∈ A, F i ⊆ E) (hj : 0 ≤ J) (hl : 0 < L)
    (hi : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ((F i ∩ F j).card:ℝ) ≤ J)
    (hw : ∀ i ∈ A, L ≤ ((F i).card:ℝ)) :
    (A.card:ℝ)*L ≤ 2*E.card ∨ L^2 ≤ 2*E.card*J := by
  refine moment (by exact_mod_cast ha) hl ?_ (incidences h hj hi)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum hw


end

end Steps.Returns
