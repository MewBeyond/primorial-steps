import Steps.SieveSeries
import Mathlib.Tactic.FieldSimp

/-! Explicit uniform lower bound and truncation error for the density. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b d n R : ℕ}

lemma reciprocal_step (h : 0 < n) :
    1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ)-1/((n:ℝ)+1) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h
  field_simp
  linarith

lemma difference (b : ℕ) (hr : 0 < R) (hn : R ≤ n) :
    |mass b n - mass b R| ≤ 1/(R:ℝ)-1/(n:ℝ) := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hh := coeff_le b (n+1)
    rw [Nat.cast_add,Nat.cast_one] at hh ⊢
    have hv := hh.trans (reciprocal_step (hr.trans_le hn))
    rw [mass_step,add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add ih hv).trans_eq (by ring))

lemma mass_error (b : ℕ) (hr : 0 < R) : |density b - mass b R| ≤ 1/(R:ℝ) := by
  refine le_of_tendsto ((mass_limit b).sub_const _).abs ?_
  filter_upwards [eventually_ge_atTop R] with n hn
  exact (difference b hr hn).trans (sub_le_self _ (by positivity))

lemma density_bounds (b : ℕ) : 1/4 ≤ density b ∧ density b ≤ 2 := by
  have h₁ : mass b 1 = 1 := by simp [mass,coeff,value]
  have hh := abs_le.mp (mass_error b (by decide : 0 < 2))
  rw [mass_step b 1,h₁] at hh
  have hv := abs_le.mp (coeff_le b 2)
  norm_num at hh hv
  constructor <;> linarith


end

end Steps.Sieve
