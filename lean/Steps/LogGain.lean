import Steps.LargeValues

/-! Converting an integer height certificate into an exponential gain. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial
open Filter

noncomputable def gain (c : ℝ) (x : ℕ) :=
  Real.exp (c*Real.log x / Real.log (Real.log x))

lemma log_two_lower : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
  linarith

lemma Span.log_bounds {n B x : ℕ} (h : Span n B x) (hn : 2 ≤ n) :
    0 < Real.log (Real.log x) ∧ Real.log x ≤ B*(n:ℝ)*Real.log (Real.log x) := by
  have hl := Real.log_le_log (show (0:ℝ) < 2^(6*n) by positivity)
    (show (2:ℝ)^(6*n) ≤ x by exact_mod_cast h.1)
  have hx := show 0 < x from (Nat.zero_le n).trans_lt h.big
  have hu := Real.log_le_log (show (0:ℝ) < x by positivity)
    (show (x:ℝ) ≤ (n:ℝ)^(B*n) by exact_mod_cast h.2)
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hl
  rw [Real.log_pow,Nat.cast_mul] at hu
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (n:ℝ) ≤ Real.log x := by nlinarith only [hl,log_two_lower,hn']
  exact ⟨Real.log_pos (by linarith),hu.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) hb) (by positivity))⟩

lemma Span.absorb {n B x A : ℕ} (h : Span n B x) (hn : 2 ≤ n)
    (hb : 0 < B) (ha : 2*A ≤ n) :
    (A:ℝ)*gain (Real.log 2/(2*B)) x ≤ (2:ℝ)^n := by
  obtain ⟨hl,hu⟩ := h.log_bounds hn
  have h' : (A:ℝ) ≤ (2:ℝ)^A := by exact_mod_cast (Nat.lt_two_pow_self (n := A)).le
  refine (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_log (by positivity : (0:ℝ) < 2^A),
    ← Real.exp_log (by positivity : (0:ℝ) < 2^n),← Real.exp_add,Real.exp_le_exp,
    Real.log_pow,Real.log_pow]
  have ha' : 2*(A:ℝ) ≤ n := by exact_mod_cast ha
  have h₂ := log_two_lower
  have hu' : Real.log 2 / (2*(B:ℝ))*Real.log x / Real.log (Real.log x) ≤
      n*Real.log 2 / 2 := by
    rw [div_le_iff₀ hl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ Real.log 2 by linarith)]
  nlinarith only [hu',mul_le_mul_of_nonneg_right ha' (show 0 ≤ Real.log 2 by linarith)]

end Steps.Grid
