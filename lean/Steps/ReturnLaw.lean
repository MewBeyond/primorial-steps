import Steps.ReturnLower
import Steps.ReturnUpper

/-! Matching order of the minimum errors, even with a logarithmic factor in the range. -/

namespace Steps.Returns

open Finset Filter Steps.Sieve
open scoped Classical BigOperators

noncomputable section

variable {m n p q s t X Y U V H D i j r : ℕ} {c δ : ℝ}

open Real
variable {a b : ℕ}

lemma changes_dominate (X t : ℕ) : failures X (affine 1 t) ≤ changes X t := by
  refine card_le_card_of_injOn (fun n => n-1) ?_ ?_
  · intro n hn
    obtain ⟨hn,hs,hf⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),fun he => hf ?_⟩
    simp only [Nat.sub_add_cancel hl] at he
    simpa only [affine,mul_one] using he.mp hs
  intro i hi j hj he
  dsimp only at he
  have := (mem_Icc.mp (mem_filter.mp hi).1).1
  have := (mem_Icc.mp (mem_filter.mp hj).1).1
  omega

lemma enough_room (hx : 0 < X) (hh : 8 ≤ (X:ℝ)^(1/22:ℝ)) (hy : 512 ≤ Y)
    (h : (Y:ℝ)^3 ≤ X*log Y) : (Y:ℝ) ≤ (X:ℝ)^(4/11:ℝ) := by
  have hu : (0:ℝ) < Y := by positivity
  have hv : (0:ℝ) < X := by positivity
  apply (rpow_le_rpow_iff hu.le (by positivity) (show (0:ℝ)<23/8 by norm_num)).mp
  rw [← rpow_mul hv.le,show (4/11:ℝ)*(23/8)=1+1/22 by norm_num,rpow_add hv,rpow_one]
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hu (1/8))
  rw [← rpow_add hu,show (23/8:ℝ)+1/8=3 by norm_num,rpow_ofNat]
  refine h.trans ?_
  have hl := log_le_rpow_div hu.le (show (0:ℝ) < 1/8 by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hl hv.le,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (X:ℝ)*(Y:ℝ)^(1/8:ℝ) by positivity)]

theorem matching :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, 512 ≤ Y → (Y:ℝ)^3 ≤ X*log Y →
      (∀ s t : ℕ, 0 < t*s^2 → t*s^2 ≤ 4^(6*Y) →
        (X:ℝ) ≤ 84934656 * failures X (affine s t) * Y * log Y) ∧
      (∀ t : ℕ, 0 < t → t ≤ 4^(6*Y) →
        (X:ℝ) ≤ 84934656 * changes X t * Y * log Y) ∧
      4^(4*Y) ≤ 2*(candidates X Y).card ∧
      ∃ t : ℕ, 0 < t ∧ t ≤ 4^(6*Y) ∧ (changes X t:ℝ)*Y*log Y ≤ 52*X := by
  filter_upwards [eventually_gt_atTop 0,(go_up (show (0:ℝ)<1/22 by norm_num)).eventually
    (eventually_ge_atTop 8),lower_uniform (show (4/11:ℝ)<679/1826 by norm_num)]
    with X hx he hl
  intro Y hy hh
  have hv := hl Y hy (enough_room hx he hy hh)
  have hg := log_scale hy
  have hb (s t : ℕ) (h : 0 < t*s^2) (ht : t*s^2 ≤ 4^(6*Y)) :
      (X:ℝ) ≤ 84934656 * failures X (affine s t) * Y * log Y :=
    cubic_range (by exact_mod_cast (show 2 ≤ Y by omega)) hg (by positivity)
      (by positivity) hh (hv s t h ht)
  refine ⟨hb,?_,upper hy hx,exists_shift hy hx⟩
  intro t ht hu
  exact (hb 1 t (by simpa using ht) (by simpa using hu)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast changes_dominate X t) (by norm_num)) (by positivity)) (by linarith))


end

end Steps.Returns
