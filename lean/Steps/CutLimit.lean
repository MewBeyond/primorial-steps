import Steps.Spiral

/-! Convergence with a prescribed error from summable radial increments. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

lemma long_error {F : ℕ → ℂ} {V : ℕ → ℝ} {N : ℕ}
    (h : ∀ i ≥ N, ‖F (i+1)-F i‖ ≤ V i - V (i+1))
    {n m : ℕ} (hn : N ≤ n) (hm : n ≤ m) :
    ‖F n - F m‖ ≤ V n - V m := by
  have he := (norm_sum_le (Ico n m) (fun i => F (i+1)-F i)).trans
    (sum_le_sum (fun i hi => h i (hn.trans (mem_Ico.mp hi).1)))
  rw [sum_Ico_sub F hm] at he
  rw [norm_sub_rev,← neg_sub (V m),← sum_Ico_sub V hm,← sum_neg_distrib]
  simpa only [neg_sub] using he

lemma radial_limit {F : ℕ → ℂ} {V : ℕ → ℝ}
    (hv : ∀ i, 0 ≤ V i) (ht : Tendsto V atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, ‖F (i+1)-F i‖ ≤ V i - V (i+1)) :
    ∃ A : ℂ, ∀ᶠ n in atTop, ‖F n - A‖ ≤ V n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hd (n m : ℕ) (hn : N ≤ n) (hm : n ≤ m) : dist (F n) (F m) ≤ V n :=
    (dist_eq_norm _ _).le.trans ((long_error hN hn hm).trans
      (sub_le_self _ (hv m)))
  have hc : CauchySeq F := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
    refine ⟨N+M,fun n hn => ?_⟩
    rw [dist_comm]
    exact (hd (N+M) n (by omega) hn).trans_lt (hM _ (by omega))
  obtain ⟨A,ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨A,eventually_atTop.mpr ⟨N,fun n hn => ?_⟩⟩
  rw [← dist_eq_norm]
  exact le_of_tendsto (tendsto_const_nhds.dist ha) (eventually_atTop.mpr
    ⟨n,fun m hm => hd n m hn hm⟩)

lemma spiral_radius {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (w : ℂ) :
    ‖spiral q w n‖ = (↑(q*n) : ℝ)^w.re := by
  rw [spiral,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]

lemma spiral_vanish {q : ℕ} (hq : 0 < q) {w : ℂ} (hw : w.re < 0) :
    Tendsto (fun n => ‖spiral q w n‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => q*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hq) tendsto_id
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht)
  rw [neg_neg] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (spiral_radius hq hn w).symm

lemma radial_convergence {q : ℕ} (hq : 0 < q) {w : ℂ} (hw : w.re < 0)
    {K : ℝ} (hk : 0 < K) {F : ℕ → ℂ}
    (h : ∀ᶠ n in atTop, ‖F (n+1)-F n‖ ≤ K * |‖spiral q w (n+1)‖ - ‖spiral q w n‖|) :
    ∃ A : ℂ, ∀ᶠ n in atTop, ‖F n - A‖ ≤ K * ‖spiral q w n‖ := by
  have ht := (spiral_vanish hq hw).const_mul K
  rw [mul_zero] at ht
  refine radial_limit (V:=fun n => K * ‖spiral q w n‖) (fun _ => by positivity) ht ?_
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n he hn
  have hg : ‖spiral q w (n+1)‖ < ‖spiral q w n‖ := by
    rw [spiral_radius hq (Nat.succ_pos n),spiral_radius hq hn]
    exact Real.rpow_lt_rpow_of_neg (by positivity)
      (by exact_mod_cast Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) hq) hw
  rwa [abs_of_neg (sub_neg.mpr hg),neg_sub,mul_sub] at he

end

end Steps.Inverse
