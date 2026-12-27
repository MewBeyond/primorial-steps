import Steps.ThreeIndices
import Steps.LogGain

/-! Converting the exact odd-order heights to functions of the integer x. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical
open Real

lemma iterlog {x : ℕ} (hx : 16 ≤ x) :
    2 ≤ Real.log x ∧ (1:ℝ)/2 ≤ Real.log (Real.log x) := by
  have h₀ : (2:ℝ)^4 ≤ x := by norm_num;exact_mod_cast hx
  have h₁ := Real.log_le_log (by norm_num) h₀
  rw [Real.log_pow] at h₁
  norm_num at h₁
  have h₂ : 2 ≤ Real.log x := by linarith [Grid.log_two_lower]
  exact ⟨h₂,Grid.log_two_lower.trans (Real.log_le_log (by norm_num) h₂)⟩

lemma cubic_size {u x : ℕ} (hu : 16 ≤ u) (hl : u ≤ x) (hx : x ≤ 4*(3*u)^(4*u^2)) :
    Real.log x / Real.log (Real.log x) ≤ 40*(u:ℝ)^2 := by
  obtain ⟨h₁,h₂⟩ := iterlog (hu.trans hl)
  have h₃ : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
  have h₄ : 0 < (u:ℝ) := by linarith
  have h₅ : 1 ≤ (u:ℝ)^2 := one_le_pow₀ h₃
  apply (div_le_iff₀ (by linarith : 0 < Real.log (Real.log x))).mpr
  rcases le_total (Real.log x) (u:ℝ) with h|h
  · nlinarith only [h, h₃, h₅, mul_le_mul_of_nonneg_left h₂ (sq_nonneg (u:ℝ))]
  have hp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have he : (x:ℝ) ≤ 4*(3*u:ℝ)^(4*u^2) := by exact_mod_cast hx
  have hv := Real.log_le_log hp he
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) h₄.ne'] at hv
  push_cast at hv
  have h₆ : Real.log 3 + Real.log u ≤ 5*Real.log (Real.log x) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),Real.log_le_log h₄ h]
  have h₇ := mul_le_mul_of_nonneg_left h₆ (sq_nonneg (u:ℝ))
  have h₈ : (1:ℝ)/2 ≤ u^2*Real.log (Real.log x) :=
    h₂.trans (le_mul_of_one_le_left (by linarith) h₅)
  linarith only [hv,h₇,h₈,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem log_cubic (T : ℕ) :
    ∃ x a b : ℕ, T < x ∧ 16 ≤ x ∧ a^3 ∣ x ∧ b^3 ∣ x+1 ∧
      (Real.log x/Real.log (Real.log x))^3*(x:ℝ)^3 ≤ 160^3*((a:ℝ)*b)^(2*3) := by
  obtain ⟨u,x,a,b,hu,hl,hx,ha,hb,h⟩ := cubic_growth (T+16)
  refine ⟨x,a,b,by omega,by omega,ha,hb,?_⟩
  have h₀ := cubic_size (by omega) hl hx
  have h₁ : (u:ℝ)^2*x ≤ 4*((a:ℝ)*b)^2 := by exact_mod_cast h
  have h₂ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (x:ℝ) by positivity)
  obtain ⟨hp,hp'⟩ := iterlog (x := x) (by omega)
  have h₃ : 0 ≤ Real.log x/Real.log (Real.log x) := div_nonneg (by linarith) (by linarith)
  have hv : Real.log x/Real.log (Real.log x)*x ≤ 160*((a:ℝ)*b)^2 := by
    linarith only [h₁,h₂]
  simpa only [mul_pow,← pow_mul] using pow_le_pow_left₀ (by positivity) hv 3

lemma quintic_log_size {t x a b : ℕ} (H : 0 < x) (hu : x+1 ≤ 1000^(12*t^5))
    (h : t^4*x ≤ 8827*(a*b)^4) :
    (Real.log x)^4*(x:ℝ)^5 ≤ (12*Real.log 1000)^4*8827^5*((a:ℝ)*b)^(4*5) := by
  have he : (x:ℝ) ≤ (1000:ℝ)^(12*(t)^5) := by exact_mod_cast (Nat.le_succ x).trans hu
  have hp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hv := Real.log_le_log hp he
  rw [Real.log_pow] at hv
  push_cast at hv
  have hw : ((t:ℝ))^4*x ≤ 8827*((a:ℝ)*b)^4 := by exact_mod_cast h
  calc
    _ ≤ (12*((t:ℝ))^5*Real.log 1000)^4*(x:ℝ)^5 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hv _) (by positivity)
    _ = (12*Real.log 1000)^4*(((t:ℝ))^4*x)^5 := by ring
    _ ≤ (12*Real.log 1000)^4*(8827*((a:ℝ)*b)^4)^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw _) (by positivity)
    _ = _ := by ring

theorem log_quintic (T : ℕ) :
    ∃ x a b : ℕ, T < x ∧ 16 ≤ x ∧ a^5 ∣ x ∧ b^5 ∣ x+1 ∧
      (Real.log x)^4*(x:ℝ)^5 ≤ (12*Real.log 1000)^4*8827^5*((a:ℝ)*b)^(4*5) := by
  let n := T+16
  obtain ⟨x,a,b,hl,hu,ha,hb,h⟩ := quintic_growth (show 0 < n by unfold n;omega)
  have H := lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 23) (n := n)) hl
  unfold n at H
  refine ⟨x,a,b,by omega,by omega,ha,hb,?_⟩
  exact quintic_log_size (by omega) hu h

end Steps.Spacing
