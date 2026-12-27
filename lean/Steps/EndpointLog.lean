import Steps.EvenLog

/-! Quantitative neighbor estimates at the exact exponent, without a radical hypothesis. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical
open Real

noncomputable def factorLog (k x : ℕ) : ℝ :=
  if k = 3 then (Real.log x / Real.log (Real.log x))^3
  else if k = 5 then (Real.log x)^4
  else Real.exp (logSlope k*Real.log (Real.log x))

def EndpointLog (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, ∃ x a b : ℕ, T < x ∧ 16 ≤ x ∧
    a^k ∣ x ∧ b^k ∣ x+1 ∧ factorLog k x*(x:ℝ)^k ≤ C*((a:ℝ)*b)^((k-1)*k)

theorem endpoint_log {k : ℕ} (hk : 3 ≤ k) (hc : Matched k) : EndpointLog k := by
  rcases hc with rfl | rfl | he
  · exact ⟨160^3,by norm_num,log_cubic⟩
  · have h : 0 < Real.log 1000 := Real.log_pos (by norm_num)
    exact ⟨(12*Real.log 1000)^4*8827^5,by positivity,log_quintic⟩
  have h₁ : k ≠ 3 := fun e => by subst k;exact (by decide : ¬ Even 3) he
  have h₂ : k ≠ 5 := fun e => by subst k;exact (by decide : ¬ Even 5) he
  have h₃ : 0 < logConstant k := Real.exp_pos _
  refine ⟨logConstant k*(k+1:ℝ)^k,by positivity,fun T => ?_⟩
  simpa only [factorLog,if_neg h₁,if_neg h₂] using log_even (by omega) he T

theorem parts_log {m k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k) (hc : Matched k) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, ∃ x : ℕ, T < x ∧ 16 ≤ x ∧
      factorLog k x*(x:ℝ)^k ≤ C*(parts m k x:ℝ)^(k-1) ∧
      parts m k x ≤ part k (form m x 1) := by
  obtain ⟨C,hC,h⟩ := endpoint_log hk hc
  refine ⟨C,hC,fun T => ?_⟩
  obtain ⟨x,a,b,hx,h₀,ha,hb,hg⟩ := h T
  have hp : 0 < x := by omega
  refine ⟨x,hx,h₀,hg.trans (mul_le_mul_of_nonneg_left ?_ hC.le),parts_le _ _ hp⟩
  rw [mul_comm (k-1),pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast pair_lower hp hm ha hb) _

end Steps.Spacing
