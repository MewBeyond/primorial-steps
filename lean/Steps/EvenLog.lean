import Steps.OddLog

/-! Even orders retain the entire factor k in the geometric sum. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical
open Real

noncomputable def logSlope (k : ℕ) : ℝ := (k:ℝ)-1-Real.log 2/Real.log k

lemma slope_exp {k : ℕ} (hk : 4 ≤ k) :
    0 < logSlope k ∧ Real.exp (logSlope k*Real.log k) = (k:ℝ)^(k-1)/2 := by
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hl := Real.log_pos (show (1:ℝ)<k by linarith)
  constructor
  · have hh : Real.log 2/Real.log k ≤ 1 :=
      (div_le_one hl).mpr (Real.log_le_log (by norm_num) (by linarith))
    unfold logSlope
    linarith
  have he : logSlope k*Real.log k = ((k-1:ℕ):ℝ)*Real.log k-Real.log 2 := by
    rw [logSlope,sub_mul,div_mul_cancel₀ _ hl.ne',Nat.cast_sub (by omega),Nat.cast_one]
  rw [he,Real.exp_sub,Real.exp_nat_mul,Real.exp_log hp,Real.exp_log (by norm_num)]

noncomputable def logConstant (k : ℕ) :=
  Real.exp (logSlope k * (Real.log k + Real.log (Real.log (2*(k+1:ℝ)))))

lemma even_log_size {k j x : ℕ} (hk : 4 ≤ k) (hx : 16 ≤ x)
    (hu : x+1 ≤ (2*(k+1))^(k^(j*k+1))) :
    Real.exp (logSlope k * Real.log (Real.log x)) ≤
      logConstant k * (((k:ℝ)^(k-1)/2)^j)^k := by
  have hx' : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h₀ : (x:ℝ) ≤ (2*(k+1:ℝ))^(k^(j*k+1)) := by exact_mod_cast (Nat.le_succ x).trans hu
  have h₁ := Real.log_le_log hx' h₀
  rw [Real.log_pow] at h₁
  push_cast at h₁
  have h₂ := Real.log_le_log (lt_of_lt_of_le (by norm_num) (iterlog hx).1) h₁
  have h₃ : 0 < Real.log (2*(k+1:ℝ)) := Real.log_pos (by linarith)
  rw [Real.log_mul (by positivity) h₃.ne',Real.log_pow] at h₂
  obtain ⟨hp,he⟩ := slope_exp hk
  apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₂ hp.le)).trans_eq
  rw [logConstant,← he,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  congr 1
  ring

lemma ratio_power {k j x a b : ℕ} (h : (k^(k-1))^j*x ≤ 2^j*(k+1)*(a*b)^(k-1)) :
    (((k:ℝ)^(k-1)/2)^j)^k*(x:ℝ)^k ≤ (k+1:ℝ)^k*((a:ℝ)*b)^((k-1)*k) := by
  have h₀ : ((k:ℝ)^(k-1))^j*x ≤ (2:ℝ)^j*(k+1:ℝ)*((a:ℝ)*b)^(k-1) := by exact_mod_cast h
  have h₁ : ((k:ℝ)^(k-1)/2)^j*x ≤ (k+1:ℝ)*((a:ℝ)*b)^(k-1) := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact h₀.trans_eq (by ring)
  rw [← mul_pow,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h₁ _).trans_eq (by rw [mul_pow])

theorem log_even {k : ℕ} (hk : 4 ≤ k) (he : Even k) (T : ℕ) :
    ∃ x a b : ℕ, T < x ∧ 16 ≤ x ∧ a^k ∣ x ∧ b^k ∣ x+1 ∧
      Real.exp (logSlope k*Real.log (Real.log x))*(x:ℝ)^k ≤
        (logConstant k*(k+1:ℝ)^k)*((a:ℝ)*b)^((k-1)*k) := by
  let j := T+16
  obtain ⟨x,a,b,hx,hu,ha,hb,hg⟩ := even_growth hk he j
  have hh := (Nat.le_mul_of_pos_right j (show 0 < k by omega)).trans
    ((Nat.le_add_right _ _).trans hx)
  unfold j at hh
  refine ⟨x,a,b,by omega,by omega,ha,hb,?_⟩
  have hv := even_log_size hk (by omega) hu
  have hc : 0 < logConstant k := Real.exp_pos _
  exact (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (x:ℝ)^k)).trans
    ((mul_assoc ..).le.trans ((mul_le_mul_of_nonneg_left (ratio_power hg) hc.le).trans_eq
      (mul_assoc ..).symm))

end Steps.Spacing
