import Steps.Spiral

/-! Distinct complete-period truncations on the open critical strip. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

theorem radial_model {q : ℕ} (hq : 0 < q) (u : ℕ → ℂ) (hu : u 1 ≠ 0)
    (hp : ∀ i n, u (i+q*n) = u i) {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    ∃ c w : ℂ, c ≠ 0 ∧ w.re ≠ 0 ∧ ∀ᶠ n in atTop,
      ‖total u s (q*(n+1)) - total u s (q*n) -
        c * (spiral q w (n+1) - spiral q w n)‖ ≤
        ‖c‖/2 * |‖spiral q w (n+1)‖ - ‖spiral q w n‖| := by
  let U := Ico 1 (q+1)
  have hx : ¬∀ᶠ z in 𝓝 0, germ U u s z = 0 :=
    fun h => hu (germ_independent U u hl h 1 (by simp [U,hq]))
  obtain ⟨d,g,hg,h0,hf⟩ := (germ_analytic U u s).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hx
  let w := 1-s-(d:ℂ)
  have hw : w.re ≠ 0 := by
    simp only [w,Complex.sub_re,Complex.one_re,Complex.natCast_re]
    rcases Nat.eq_zero_or_pos d with h|h
    · rw [h,Nat.cast_zero]
      linarith
    · have : 1 ≤ (d : ℝ) := by exact_mod_cast h
      linarith
  obtain ⟨c,hc,he⟩ := radial_error hq w hw g hg h0
  refine ⟨c,w,hc,hw,?_⟩
  have ht : Tendsto (invCut q) atTop (𝓝[≠] (0 : ℂ)) := recip_limit hq
  filter_upwards [eventually_gt_atTop (0 : ℕ),ht.eventually he,
    (ht.mono_right nhdsWithin_le_nhds).eventually hf] with n hn h1 h2
  rw [period_delta hq u hp s hn,spiral_delta hq hn w,radius_delta hq hn w]
  change germ (Ico 1 (q+1)) u s (invCut q n) = _ at h2
  rw [h2,sub_zero,smul_eq_mul,← mul_assoc,transfer_power hq hn s]
  have hj : spiral q (1-s-d) n = spiral q w n := rfl
  rw [hj,mul_assoc,mul_left_comm c,← mul_sub,norm_mul,mul_left_comm (‖c‖/2)]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

theorem periods_distinct {q : ℕ} (hq : 0 < q) (u : ℕ → ℂ) (hu : u 1 ≠ 0)
    (hp : ∀ i n, u (i+q*n) = u i) {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m > n, total u s (q*n) ≠ total u s (q*m) := by
  obtain ⟨c,w,hc,hw,h⟩ := radial_model hq u hu hp hl hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N+1,fun n hn m hm => ?_⟩
  have hstep : ∀ i ∈ Ico n m, N ≤ i ∧ 0 < i :=
    fun i hi => by have hh := mem_Ico.mp hi; omega
  have he := spiral_mono hq hw
  apply unequal_cuts (P:=spiral q w) (T:=fun i => total u s (q*i)) hc hm
  · exact he.elim (fun l => (l n m (by omega) hm).ne) (fun l => (l n m (by omega) hm).ne')
  · exact he.imp (fun l i hi => l i _ (hstep i hi).2 (Nat.lt_succ_self i))
      (fun l i hi => l i _ (hstep i hi).2 (Nat.lt_succ_self i))
  · exact fun i hi => hN i (hstep i hi).1

theorem periods_nonzero {q : ℕ} (hq : 0 < q) (u : ℕ → ℂ) (hu : u 1 ≠ 0)
    (hp : ∀ i n, u (i+q*n) = u i) {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    ∀ᶠ n in atTop, total u s (q*n) ≠ 0 := by
  obtain ⟨N,hN⟩ := periods_distinct hq u hu hp hl hr
  by_cases he : ∃ n ≥ N, total u s (q*n) = 0
  · obtain ⟨n,hn,h⟩ := he
    filter_upwards [eventually_gt_atTop n] with m hm
    exact fun hz => hN n hn m hm (h.trans hz.symm)
  push Not at he
  exact eventually_atTop.mpr ⟨N,he⟩

end

end Steps.Inverse
