import Steps.CutCompare

/-! Absolute error accounting for one new prime. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

lemma insert_error {r t v b : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) (_hr : 0 ≤ r)
    (hb : 0 ≤ b) {h₁ h₂ y z a : ℂ}
    (h : ‖y‖ + ‖a‖ ≤ r * ‖z‖)
    (he : ‖h₁‖ ≤ t * (v * ‖y‖) * b)
    (hf : ‖h₂‖ ≤ t * v * b) :
    ‖h₁ - a*h₂‖ ≤ r*t * v * ‖z‖ * b := by
  apply (norm_sub_le h₁ (a*h₂)).trans
  rw [norm_mul]
  calc
    _ ≤ t * (v * ‖y‖) * b + ‖a‖ * (t * v * b) :=
      add_le_add he (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
    _ = (‖y‖ + ‖a‖) * (t*v*b) := by ring
    _ ≤ r * ‖z‖ * (t*v*b) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

lemma step_error {p X : ℕ} (hp : p.Prime) (hx : 0 < X) {L : ℝ} (hl : 0 ≤ L)
    {w A c u v a : ℂ} (hv : ‖(p:ℂ)^w‖ + ‖a‖ ≤ surcharge p * ‖(p:ℂ)^w - a‖)
    (h₁ : ‖u - (A + c * (↑(p*X):ℂ)^w)‖ ≤ L / (↑(p*X):ℝ) * ‖(↑(p*X):ℂ)^w‖)
    (h₂ : ‖v - (A + c * (X:ℂ)^w)‖ ≤ L / (X:ℝ) * ‖(X:ℂ)^w‖) :
    ‖(u - a*v) - (A * (1-a) + c*((p:ℂ)^w-a)*(X:ℂ)^w)‖ ≤
      (surcharge p * L / (X:ℝ) * ‖(p:ℂ)^w-a‖) * ‖(X:ℂ)^w‖ := by
  have hr : 0 ≤ surcharge p := zero_le_one.trans (surcharge_ge hp)
  rw [nat_mul_cpow,norm_mul] at h₁
  have hh : L / (↑(p*X):ℝ) ≤ L / (X:ℝ) :=
    div_le_div_of_nonneg_left hl (by positivity)
      (by exact_mod_cast Nat.le_mul_of_pos_left X hp.pos)
  have hb : ‖u - (A + c * ((p:ℂ)^w * (X:ℂ)^w))‖ ≤ L/(X:ℝ) *
      (1 * ‖(p:ℂ)^w‖) * ‖(X:ℂ)^w‖ := by
    rw [one_mul,mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_right hh (by positivity))
  have hc := insert_error (h₂:=v - (A + c * (X:ℂ)^w)) (by positivity : 0 ≤ L/(X:ℝ)) zero_le_one hr
    (norm_nonneg ((X:ℂ)^w)) hv hb (by simpa only [mul_one] using h₂)
  rw [show (u - a*v) - (A * (1-a) + c*((p:ℂ)^w-a)*(X:ℂ)^w) =
      (u - (A + c * ((p:ℂ)^w * (X:ℂ)^w))) - a * (v - (A + c * (X:ℂ)^w)) by ring]
  exact hc.trans (le_of_eq (by ring))

end

end Steps.Inverse
