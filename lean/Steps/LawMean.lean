import Steps.LawTransform

/-! A bounded partial-sum form of the Wiener–Ikehara implication. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

theorem mean_value {f : ℕ → ℝ} {C d : ℝ} (hf : ∀ n, 0 ≤ f n) (hc : 0 ≤ C)
    (hu : ∀ n, partialSum f n ≤ C*n) (hr : RegularAtOne f d) :
    Tendsto (fun n : ℕ => partialSum f n/(n:ℝ)-d) atTop (𝓝 0) := by
  have hb := disc_bound hf hc hu d
  have hm := meas_discrepancy f d
  have hd := tends hm (fun u hu => if_neg (not_lt_of_ge hu)) hb (has_boundary hf hc hu hr)
  have ht := unblur hm hb (disc_narrow hf hc hu d) hd
  refine (ht.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply,discrepancy,if_pos (Real.log_pos hn'),profile,Real.exp_neg,
    Real.exp_log (zero_lt_one.trans hn'),Nat.floor_natCast,div_eq_mul_inv]

end

end Steps.PrimeLaw
