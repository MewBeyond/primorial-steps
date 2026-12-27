import Steps.SieveExponential

/-! A robust lower bound for one-sided returns of the initial squarefree pattern. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}
variable {p r s t U : ℕ} {c : ℝ}

lemma loss_bound (h : 2*c+δ < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ U e : ℕ, (U:ℝ) ≤ (X:ℝ)^c → (e:ℝ) ≤ (X:ℝ)^δ →
      2*U^2*e < X := by
  filter_upwards [eventually_gt_atTop 0,(go_up (sub_pos.mpr h)).eventually
    (eventually_gt_atTop 2)] with X hX hx
  intro U e hu he
  have hp : (0:ℝ) < X := by exact_mod_cast hX
  have hs : (U:ℝ)^2 ≤ (X:ℝ)^(2*c) := by
    rw [mul_comm (2:ℝ),Real.rpow_mul hp.le,Real.rpow_two]
    exact pow_le_pow_left₀ (by positivity) hu _
  have hh : 2*(U:ℝ)^2*e < X := by
    calc
      _ ≤ 2*(X:ℝ)^(2*c)*(X:ℝ)^δ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) he (by positivity) (by positivity)
      _ = 2*(X:ℝ)^(2*c+δ) := by rw [mul_assoc,Real.rpow_add hp]
      _ < (X:ℝ)^(1-(2*c+δ))*(X:ℝ)^(2*c+δ) :=
        mul_lt_mul_of_pos_right hx (by positivity)
      _ = _ := by rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
  exact_mod_cast hh

theorem affine_lower (hc : 0 < c) (hd : c < 679/1826) (he : δ < 1-2*c) :
    ∀ᶠ X : ℕ in atTop, ∀ s t : ℕ, 0 < s → 0 < t →
      (failures X (affine s t):ℝ) ≤ (X:ℝ)^δ →
        Real.exp ((X:ℝ)^c) < ((t*s^2:ℕ):ℝ) := by
  obtain ⟨d,h₁,h₂⟩ := exists_between
    (lt_min hd (by linarith : c < (1-δ)/2))
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  filter_upwards [affine_rigidity h₃,big_cutoff hc h₁,
    loss_bound (show 2*d+δ < 1 by linarith)] with X hh hx hy
  intro s t hs ht hf
  obtain ⟨U,hu,hp⟩ := hx
  have hv := Nat.le_of_dvd (by positivity) (hh U hu s t (hy U _ hu hf))
  have hw := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hv
  exact hp.trans_le (by exact_mod_cast hw)

theorem return_lower (hc : 0 < c) (hd : c < 679/1826) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℕ, 0 < t → Forwards X t → Real.exp ((X:ℝ)^c) < (t:ℝ) := by
  filter_upwards [affine_lower hc hd (show 0 < 1-2*c by linarith)] with X hh
  intro t ht hf
  simpa using hh 1 t (by decide) ht (by rw [no_failures hf];simp)


end

end Steps.Sieve
