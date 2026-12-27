import Steps.ReturnMismatch

/-! Counting along either axis of the rectangle of positions and candidate shifts. -/

namespace Steps.Returns

open Finset Filter Steps.Sieve
open scoped Classical BigOperators

noncomputable section

variable {m n p q s t X Y U V H D i j r : ℕ} {c δ : ℝ}

open Real
variable {a b : ℕ}

def score (Y U n : ℕ) := ∑ p ∈ large Y U.sqrt, mark p n

lemma mark_bound (hc : (p^2).Coprime b) (hp : 0 < p) (a m : ℕ) :
    (∑ i ∈ range m, mark p (a+i*b)) ≤ (m:ℝ)*(1/(p:ℝ)^2)+1 := by
  unfold mark
  rw [sum_boole,mul_one_div]
  refine le_trans (b:=((m/p^2:ℕ):ℝ)+1) ?_ ?_
  · exact_mod_cast count_high hc a m
  exact add_le_add_right ((le_div_iff₀ (by positivity)).mpr
    (by exact_mod_cast Nat.div_mul_le_self m (p^2))) _

lemma original_bound (hp : 0 < p) (X : ℕ) :
    ∑ i ∈ range X, mark p (i+1) ≤ (X:ℝ)*(1/(p:ℝ)^2) := by
  let S := (range X).filter fun i => p^2 ∣ i+1
  have hv : S.card ≤ X/p^2 := by
    have hh (i) (hi : i ∈ S) : p^2*((i+1)/p^2) = i+1 :=
      Nat.mul_div_cancel' (mem_filter.mp hi).2
    refine le_trans ?_ ((Nat.card_Icc 1 (X/p^2)).trans (Nat.add_sub_cancel _ _)).le
    refine card_le_card_of_injOn (fun i => (i+1)/p^2) ?_ ?_
    · intro i hi
      refine mem_Icc.mpr ⟨?_,Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1)⟩
      exact Nat.pos_of_mul_pos_left (by rw [hh _ hi];omega : 0 < p^2*((i+1)/p^2))
    intro i hi j hj he
    exact Nat.succ.inj ((hh i hi).symm.trans ((congrArg (p^2*·) he).trans (hh j hj)))
  unfold mark
  rw [sum_boole,mul_one_div]
  exact le_trans (by exact_mod_cast hv : (S.card:ℝ) ≤ ((X/p^2:ℕ):ℝ))
    ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self X (p^2)))

theorem score_average (hy : 512 ≤ Y)
    (hc : ∀ p : ℕ, p.Prime → Y < p → (p^2).Coprime b) (a m U : ℕ) :
    (∑ i ∈ range m, score Y U (a+i*b)) ≤ (m:ℝ)*(12/(Y*log Y)) + U.sqrt := by
  unfold score
  rw [sum_comm]
  refine (sum_le_sum (s:=large Y U.sqrt) (g:=fun p : ℕ => (m:ℝ)*(1/(p:ℝ)^2)+1) (fun p hp =>
    mark_bound (hc _ (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2)
      (mem_filter.mp hp).2.1.pos a m)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  apply add_le_add (mul_le_mul_of_nonneg_left (prime_tail (A:=large Y U.sqrt) hy
    (fun _ hp => (mem_filter.mp hp).2)) (Nat.cast_nonneg _))
  exact_mod_cast (card_filter_le (Icc 1 U.sqrt) (fun p => p.Prime ∧ Y < p)).trans
    ((Nat.card_Icc _ _).trans (Nat.add_sub_cancel _ _)).le

theorem score_initial (hy : 512 ≤ Y) (X U : ℕ) :
    (∑ i ∈ range X, score Y U (i+1)) ≤ (X:ℝ)*(12/(Y*log Y)) := by
  unfold score
  rw [sum_comm]
  refine (sum_le_sum (s:=large Y U.sqrt) (g:=fun p : ℕ => (X:ℝ)*(1/(p:ℝ)^2)) (fun p hp =>
    original_bound (mem_filter.mp hp).2.1.pos X)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (prime_tail (A:=large Y U.sqrt) hy (fun _ hp => (mem_filter.mp hp).2))
    (Nat.cast_nonneg _)


end

end Steps.Returns
