import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A second-moment estimate for sets with bounded pairwise intersections. -/

namespace Steps.Returns

open Finset
open scoped Classical BigOperators

noncomputable section

variable {ι α : Type} [DecidableEq α] {A : Finset ι} {E : Finset α} {F : ι → Finset α}
  {L J : ℝ}

def hit (F : ι → Finset α) (i : ι) (n : α) : ℝ :=
  if n ∈ F i then 1 else 0

lemma hit_sum (h : ∀ i ∈ A, F i ⊆ E) :
    (∑ n ∈ E, ∑ i ∈ A, hit F i n) = ∑ i ∈ A, ((F i).card:ℝ) := by
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [show ∑ n ∈ E, hit F i n = ((E.filter (· ∈ F i)).card:ℝ) from sum_boole _ _]
  rw [filter_mem_eq_inter,inter_eq_right.mpr (h _ hi)]

lemma hit_pair {i j : ι} (h : F i ⊆ E) :
    (∑ n ∈ E, hit F i n * hit F j n) = ((F i ∩ F j).card:ℝ) := by
  have he : E.filter (fun n => n ∈ F i ∧ n ∈ F j) = F i ∩ F j := by
    ext n
    simp only [mem_filter,mem_inter]
    exact ⟨fun hh => hh.2,fun hh => ⟨h hh.1,hh⟩⟩
  rw [← he,← sum_boole]
  refine sum_congr rfl fun n _ => ?_
  unfold hit
  split_ifs <;> simp_all only [one_mul,zero_mul,mul_zero] <;> tauto

lemma hit_square (h : ∀ i ∈ A, F i ⊆ E) (hj : 0 ≤ J)
    (hi : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ((F i ∩ F j).card:ℝ) ≤ J) :
    ∑ n ∈ E, (∑ i ∈ A, hit F i n)^2 ≤
      (∑ i ∈ A, ((F i).card:ℝ)) + (A.card:ℝ)^2 * J := by
  simp only [pow_two,sum_mul_sum]
  rw [sum_comm, mul_assoc,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun i ht => ?_
  rw [sum_comm,← sum_erase_add _ _ ht,hit_pair (h i ht),inter_self]
  rw [add_comm]
  apply add_le_add le_rfl
  refine (sum_le_card_nsmul _ _ J ?_).trans ?_
  · intro j hh
    rw [hit_pair (h i ht)]
    exact hi i ht j (mem_erase.mp hh).2 (mem_erase.mp hh).1.symm
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le) hj

theorem incidences (h : ∀ i ∈ A, F i ⊆ E) (hj : 0 ≤ J)
    (hi : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ((F i ∩ F j).card:ℝ) ≤ J) :
    (∑ i ∈ A, ((F i).card:ℝ))^2 ≤ E.card *
      ((∑ i ∈ A, ((F i).card:ℝ)) + (A.card:ℝ)^2 * J) := by
  have hd := sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) (fun n => ∑ i ∈ A, hit F i n)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hit_sum h] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (hit_square h hj hi) (Nat.cast_nonneg _))


end

end Steps.Returns
