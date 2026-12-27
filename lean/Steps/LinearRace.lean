import Steps.LcmRace

/-! Any nontrivial linear combination oscillates on the same scale. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

lemma linear_gain {ι : Type} [DecidableEq ι] {S : Finset ι} {z : ι} {u : ι → ℕ → ℝ}
    {c : ι → ℝ} {s t : Bool} {A B C : ℝ} {m : ℕ}
    (hz : z ∈ S) (hc : c z ≠ 0) (hst : sign s*c z = |c z| * sign t)
    (hd : C = ∑ i ∈ S.erase z, |c i| * B)
    (h : Excursion S u z t ((A+C)/|c z|) B m) :
    A*Real.sqrt m < -(sign s * ∑ i ∈ S, c i*u i m) := by
  have hu : |∑ i ∈ S.erase z, c i*u i m| ≤ C*Real.sqrt m := by
    rw [hd,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2 i (mem_erase.mp hi).2 (mem_erase.mp hi).1)
      (abs_nonneg _)
  rw [← abs_sign s,abs_le] at hu
  have hp := mul_lt_mul_of_pos_left h.1 (abs_pos.mpr hc)
  rw [← mul_assoc,mul_div_cancel₀ _ (abs_ne_zero.mpr hc)] at hp
  rw [← sum_erase_add _ _ hz,mul_add,← mul_assoc _ (c z),hst]
  linarith only [hp,hu.2]

theorem linear_both {B : Finset ℕ} {z : ℕ × ℕ} (h : Signals B) (hz : z ∈ entries B)
    {c : ℕ × ℕ → ℝ} (hc : c z ≠ 0) (s : Bool) {A : ℝ} (ha : 0 ≤ A) :
    Thick (fun m => A*Real.sqrt m < -(sign s * ∑ i ∈ entries B, c i * deviation i m) ∧
      A*Real.sqrt m < -(sign s * ∑ i ∈ entries B, c i * lcmDev i m)) := by
  obtain ⟨t,ht⟩ : ∃ t : Bool, sign s*c z = |c z| * sign t := by
    rcases lt_or_gt_of_ne hc with hn | hp
    · refine ⟨!s,?_⟩
      rw [abs_of_neg hn]
      cases s <;> simp [sign]
    exact ⟨s,by rw [abs_of_pos hp,mul_comm]⟩
  obtain ⟨D,hD,hd⟩ := both_coordinates h hz t
  let C := ∑ i ∈ (entries B).erase z, |c i| * D
  have hv : 0 ≤ C := sum_nonneg (fun _ _ => by positivity)
  exact (hd ((A+C)/|c z|) (by positivity)).mono (Eventually.of_forall fun _ hh =>
    ⟨linear_gain (B := D) (C := C) hz hc ht rfl hh.1,
      linear_gain (B := D) (C := C) hz hc ht rfl hh.2⟩)

end Steps.Slope.Race
