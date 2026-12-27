import Steps.ReturnLower

/-! Two power comparisons for the incidence estimate. -/

namespace Steps.Returns

open Finset Filter Steps.Sieve
open scoped Classical BigOperators

noncomputable section

variable {m n p q s t X Y U V H D i j r : ℕ} {c δ : ℝ}

open Real
variable {a b : ℕ}

lemma beat {δ η C : ℝ} (hd : δ < η) :
    ∀ᶠ X : ℕ in atTop, C*(X:ℝ)^δ < (X:ℝ)^η := by
  filter_upwards [eventually_gt_atTop 0,(go_up (sub_pos.mpr hd)).eventually
    (eventually_gt_atTop C)] with X hx he
  have hp : (0:ℝ) < X := by positivity
  exact (mul_lt_mul_of_pos_right he (rpow_pos_of_pos hp δ)).trans_eq
    (by rw [← rpow_add hp,sub_add_cancel])

lemma beat_one (h : δ+c < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ Y e : ℕ, 512 ≤ Y → Y ≤ X → (Y:ℝ) ≤ (X:ℝ)^c →
      (e:ℝ) ≤ (X:ℝ)^δ → 36864*(e:ℝ)*Y*log Y < X := by
  let u := (1-(δ+c))/2
  have hu : 0 < u := by unfold u;linarith
  have hv : δ+c+u < 1 := by unfold u;linarith
  filter_upwards [beat (C:=36864/u) hv] with X hh
  intro Y e hy hx hY he
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl : 0 ≤ log Y := by linarith [log_scale hy]
  have hs := (log_le_log (by positivity : (0:ℝ)<Y) (by exact_mod_cast hx : (Y:ℝ) ≤ X)).trans
    (log_le_rpow_div hp.le hu)
  calc
    _ ≤ 36864*(X:ℝ)^δ*(X:ℝ)^c*((X:ℝ)^u/u) := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hY (by positivity) (by positivity))
      hs hl (by positivity)
    _ = 36864/u*(X:ℝ)^(δ+c+u) := by rw [rpow_add hp,rpow_add hp];ring
    _ < _ := by simpa only [rpow_one] using hh

lemma beat_two (h₁ : δ < 1) (h₂ : δ+4*c < 2) :
    ∀ᶠ X : ℕ in atTop, ∀ Y e : ℕ, (Y:ℝ) ≤ (X:ℝ)^c → (e:ℝ) ≤ (X:ℝ)^δ →
      42467328*(e:ℝ)*((Y:ℝ)^4+X) < (X:ℝ)^2 := by
  filter_upwards [eventually_gt_atTop 0,beat (C:=84934656) (show δ+1 < 2 by linarith),
    beat (C:=84934656) h₂] with X hx hh hv
  intro Y e hy he
  have hp : (0:ℝ) < X := by positivity
  have ht : (Y:ℝ)^4 ≤ (X:ℝ)^(4*c) := by
    rw [mul_comm (4:ℝ),rpow_mul hp.le,rpow_ofNat]
    exact pow_le_pow_left₀ (by positivity) hy _
  rw [rpow_add hp,rpow_one,rpow_two] at hh
  rw [rpow_add hp,rpow_two] at hv
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
    (add_le_add_right ht _) (by positivity) (by positivity)) ?_
  linarith only [hh,hv]


end

end Steps.Returns
