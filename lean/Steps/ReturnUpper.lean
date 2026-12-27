import Steps.ReturnRectangle

/-! At least half the candidate shifts lie below twice the average bound. -/

namespace Steps.Returns

open Finset Filter Steps.Sieve
open scoped Classical BigOperators

noncomputable section

variable {m n p q s t X Y U V H D i j r : ℕ} {c δ : ℝ}

open Real
variable {a b : ℕ}

def acceptable (X Y t : ℕ) := (changes X t:ℝ)*Y*log Y ≤ 52*X

def choices (X Y : ℕ) := (range (trials Y)).filter fun j => acceptable X Y (shift Y j)

lemma majority (hy : 512 ≤ Y) (hx : 0 < X) : trials Y ≤ 2*(choices X Y).card := by
  let G := fun j => acceptable X Y (shift Y j)
  let A := range (trials Y)
  let B := A.filter (fun j => ¬G j)
  have hlog : 0 < log Y := by linarith [log_scale hy]
  have h₁ : (B.card:ℝ)*(52*X) ≤
      (∑ j ∈ A, (changes X (shift Y j):ℝ))*Y*log Y := by
    rw [← nsmul_eq_mul,← sum_const,sum_mul,sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun j => ¬G j) A)
      (fun _ _ _ => by positivity))
    exact sum_le_sum (fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le)
  have h₂ : (B.card:ℝ)*(52*X) ≤ (trials Y:ℝ)*(26*X) := by
    refine h₁.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (rectangle hy X) (Nat.cast_nonneg Y)) hlog.le).trans_eq ?_)
    have hY : (0:ℝ) < Y := by positivity
    field_simp
  have h₃ : 2*B.card ≤ trials Y := by
    have hh : 2*(B.card:ℝ) ≤ trials Y := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < X by positivity)
      linarith only [h₂]
    exact_mod_cast hh
  have h₄ : (choices X Y).card+B.card = trials Y :=
    (filter_card_add_filter_neg_card_eq_card (s:=A) G).trans (card_range _)
  omega

def candidates (X Y : ℕ) := (Icc 1 (4^(6*Y))).filter (acceptable X Y)

theorem upper (hy : 512 ≤ Y) (hx : 0 < X) :
    4^(4*Y) ≤ 2*(candidates X Y).card := by
  refine (majority hy hx).trans (Nat.mul_le_mul_left 2 (card_le_card_of_injOn (shift Y) ?_ ?_))
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨shift_pos _ _,shift_bound hj⟩,he⟩
  intro i _ j _ he
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right
    (show 0 < stride Y from Nat.pow_pos (primorial_pos _)) he)

theorem exists_shift (hy : 512 ≤ Y) (hx : 0 < X) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 4^(6*Y) ∧ (changes X t:ℝ)*Y*log Y ≤ 52*X := by
  have hh : 0 < (candidates X Y).card :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) (upper hy hx))
  obtain ⟨t,ht⟩ := card_pos.mp hh
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  exact ⟨t,(mem_Icc.mp ht).1,(mem_Icc.mp ht).2,he⟩


end

end Steps.Returns
