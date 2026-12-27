import Steps.SievePrimorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The primorial estimate supplies many primes at which a square is missing. -/

namespace Steps.Returns

open Finset Filter Steps.Sieve
open scoped Classical BigOperators

noncomputable section

variable {m n p q s t X Y U V H D i j r : ℕ} {c δ : ℝ}

open Real

def uncovered (Y n : ℕ) :=
  (range (48*Y+1)).filter (fun p => p.Prime ∧ Y < p ∧ ¬p^2 ∣ n)

lemma uncovered_mem : p ∈ uncovered Y n ↔ p ≤ 48*Y ∧ p.Prime ∧ Y < p ∧ ¬p^2 ∣ n := by
  simp only [uncovered,mem_filter,mem_range,Nat.lt_succ_iff]

lemma covered_product (Y n : ℕ) :
    primorial (48*Y) ∣ primorial Y*n*∏ p ∈ uncovered Y n, p := by
  unfold primorial
  apply prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.prime)
  intro p hp
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  have hu := Nat.le_of_lt_succ (mem_range.mp hp)
  by_cases hl : Y < p
  · by_cases hd : p^2 ∣ n
    · exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd) _) _
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j => j)
      (uncovered_mem.mpr ⟨hu,ht,hl,hd⟩)) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_prod_of_mem (fun j => j) (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt hl)),ht⟩)) _) _

lemma product_room (hy : 512 ≤ Y) (hn : 0 < n) (hu : n ≤ 4^(6*Y)) :
    4^Y < (48*Y)^(uncovered Y n).card := by
  have hv : 0 < ∏ p ∈ uncovered Y n, p :=
    prod_pos (fun p hp => (uncovered_mem.mp hp).2.1.pos)
  have hd := Nat.le_of_dvd (by have := primorial_pos Y;positivity) (covered_product Y n)
  have hm := primorial_lower (show 512 ≤ 24*Y by omega)
  rw [show 2*(24*Y)=48*Y by ring,show 48*Y/3 = 16*Y by omega] at hm
  have hl := (Nat.pow_le_pow_right (by decide : 0 < 4) (show 7*Y+Y ≤ 16*Y by omega)).trans_lt hm
  rw [pow_add,show 7*Y=Y+6*Y by omega,pow_add] at hl
  have hk : ∏ p ∈ uncovered Y n, p ≤ (48*Y)^(uncovered Y n).card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (uncovered_mem.mp hp).1)
  exact Nat.lt_of_mul_lt_mul_left
    (hl.trans_le (hd.trans (Nat.mul_le_mul (Nat.mul_le_mul (primorial_le_4_pow Y) hu) hk)))

lemma log_four : (1:ℝ)/2 ≤ log 4 := by
  have h := log_le_sub_one_of_pos (show 0 < (4:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

lemma log_scale (hy : 512 ≤ Y) : 1/2 ≤ log Y :=
  log_four.trans (log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ Y by omega)))

theorem uncovered_many (hy : 512 ≤ Y) (hn : 0 < n) (hu : n ≤ 4^(6*Y)) :
    (Y:ℝ) ≤ 4*(uncovered Y n).card*log Y := by
  have hx : (4:ℝ)^Y < (48*(Y:ℝ))^(uncovered Y n).card := by
    exact_mod_cast product_room hy hn hu
  have hh := log_lt_log (by positivity) hx
  rw [log_pow,log_pow] at hh
  have hl : (48:ℝ) ≤ Y := by exact_mod_cast (show 48 ≤ Y by omega)
  have h : log (48*(Y:ℝ)) ≤ 2*log Y := by
    rw [log_mul (by positivity) (by positivity)]
    linarith only [log_le_log (by norm_num : (0:ℝ)<48) hl]
  linarith only [hh,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (uncovered Y n).card),
    mul_le_mul_of_nonneg_left log_four (Nat.cast_nonneg Y)]


end

end Steps.Returns
