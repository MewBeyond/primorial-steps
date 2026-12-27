import Steps.Correction

/-! Transfer a linear-growth Abel transform to the ordinary L-series. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def complexSeq (E : ℕ → ℝ) (n : ℕ) : ℂ := ↑(E n)

lemma linear_kernel {E : ℕ → ℝ} (h : LinearBound E) {s : ℂ} (hs : 1 < s.re) :
    Summable fun n => complexSeq E n * kernel n s := by
  have hb := (coeff_iff E s).mp (linear_conv h hs)
  apply Summable.of_norm_bounded (hb.mul_right ‖s‖)
  intro n
  rw [norm_mul,complexSeq,Complex.norm_real,mul_assoc,mul_comm (wt s.re n)]
  exact mul_le_mul_of_nonneg_left (kernel_bound (by linarith : 1/2 < s.re) le_rfl n)
    (norm_nonneg _)

lemma linear_boundary {E : ℕ → ℝ} (h : LinearBound E) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => complexSeq E n * (↑(n+1) : ℂ)^(-s)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hE⟩ := h
  have hv := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re-1)).comp
    tendsto_natCast_atTop_atTop |>.const_mul C
  rw [mul_zero] at hv
  apply squeeze_zero_norm' _ hv
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [norm_mul,complexSeq,Complex.norm_real,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.succ_pos n),Complex.neg_re]
  refine (mul_le_mul (hE _ hn.ne') (Real.rpow_le_rpow_of_nonpos hp
    (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ (↑(n+1):ℝ)) (by linarith : -s.re ≤ 0))
      (by positivity) (by positivity)).trans (le_of_eq ?_)
  dsimp only [Function.comp_apply]
  rw [show -(s.re-1) = -s.re+1 by ring,Real.rpow_add_one hp.ne']
  ring

lemma residual_eq (E : ℕ → ℝ) (s : ℂ) (n : ℕ) :
    (E n : ℂ) * residual n s =
      complexSeq E n * kernel n s - s * LSeries.term (coeff E) s n := by
  by_cases hn : n = 0
  · simp [hn,residual,kernel]
  rw [residual,if_neg hn,complexSeq,LSeries.term_of_ne_zero hn,coeff,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.cpow_sub _ _ (show (n:ℂ) ≠ 0 by exact_mod_cast hn),
    Complex.cpow_one,Complex.cpow_neg]
  simp only [div_eq_mul_inv]
  ring

lemma residual_identity {E : ℕ → ℝ} (h : LinearBound E) {s : ℂ} (hs : 1 < s.re) :
    correction E s = transform (complexSeq E) s - s * LSeries (coeff E) s := by
  have ht : Summable (LSeries.term (coeff E) s) := linear_conv h hs
  rw [correction,transform,LSeries,← tsum_mul_left,← (linear_kernel h hs).tsum_sub
    (ht.mul_left s)]
  exact tsum_congr (residual_eq E s)

theorem abel_one_sided {τ : Line} {E : ℕ → ℝ} (h : LinearBound E)
    (hneg : Beyond τ fun n => max 0 (-E n))
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F disc)
    (he : F =ᶠ[𝓝 centerPoint] transform (complexSeq E)) : Beyond τ E := by
  apply one_sided hneg (fun _ hs => linear_conv h hs)
    (F:=fun s => (F s - correction E s) / s)
    ((hf.sub (correction_diff h)).div differentiableOn_id (fun _ hs => disc_ne hs))
  filter_upwards [he,disc_open.eventually_mem center_in,
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds center_re)] with s hs hm hu
  rw [hs,residual_identity h (s:=s) hu,sub_sub_cancel,mul_comm, mul_div_cancel_right₀ _
    (disc_ne hm)]

end

end Steps.Inverse
