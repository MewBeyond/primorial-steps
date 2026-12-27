import Steps.CutLimit
import Steps.CutRemainder

/-! A two-term expansion valid even when the limiting constant vanishes. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def GoodOrder (s w : ℂ) := w = 1-s ∨ w.re ≤ -s.re-1

lemma spiral_down {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (w : ℂ) :
    spiral q (w-1) n = spiral q w n * invCut q n := by
  have hp : (↑(q*n):ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hq hn).ne'
  rw [spiral,spiral,Complex.cpow_sub _ _ hp,Complex.cpow_one]
  simp [div_eq_mul_inv,invCut]

lemma zero_one_exclusion (q : ℕ) (u : ℕ → ℂ) (s : ℂ) (g : ℂ → ℂ)
    (hu : germ (Ico 1 (q+1)) u s 0 = 0 → deriv (germ (Ico 1 (q+1)) u s) 0 = 0)
    (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) {d : ℕ}
    (he : ∀ᶠ z in 𝓝 (0:ℂ), germ (Ico 1 (q+1)) u s z = z^d*g z) : d ≠ 1 := by
  rintro rfl
  have hvan := he.self_of_nhds
  simp only [pow_one,zero_mul] at hvan
  have hd : HasDerivAt (germ (Ico 1 (q+1)) u s) (g 0) 0 := by
    have h : HasDerivAt (fun z : ℂ => z*g z) (g 0) 0 := by
      simpa [Pi.mul_def] using (hasDerivAt_id' (0:ℂ)).mul hg.differentiableAt.hasDerivAt
    apply h.congr_of_eventuallyEq
    simpa [Filter.EventuallyEq] using he
  exact h0 (hd.deriv.symm.trans (hu hvan))

lemma expand_one_period {q : ℕ} (hq : 0 < q)
    (u : ℕ → ℂ) (hp : ∀ i n, u (i+q*n) = u i) (s : ℂ) {d : ℕ} {w : ℂ}
    (hw : w = 1-s-(d:ℂ)) {g : ℂ → ℂ} {c : ℂ} {K : ℝ}
    (h₁ : ∀ᶠ z in 𝓝 (0:ℂ), germ (Ico 1 (q+1)) u s z = z^d*g z)
    (h₂ : ∀ᶠ z in 𝓝[≠] (0:ℂ),
      ‖z*g z-c*inc q w z‖ ≤ ‖z‖ * (K * ‖inc q (↑(w-1).re) z‖)) :
    ∀ᶠ n in atTop,
      ‖(total u s (q*(n+1)) - c * spiral q w (n+1)) -
        (total u s (q*n) - c * spiral q w n)‖ ≤
        K * |‖spiral q (w-1) (n+1)‖ - ‖spiral q (w-1) n‖| := by
  have ht : Tendsto (invCut q) atTop (𝓝[≠] (0:ℂ)) := recip_limit hq
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually h₂,
    (ht.mono_right nhdsWithin_le_nhds).eventually h₁] with n hn h2 h1
  rw [sub_sub_sub_comm,← mul_sub,period_delta hq u hp s hn,spiral_delta hq hn w,
      radius_delta hq hn (w-1),spiral_down hq hn,norm_mul,h1,← mul_assoc,
      transfer_power hq hn s,← hw,mul_assoc,mul_left_comm c,← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg (spiral q w n))).trans (le_of_eq (by ring))

def CutModel (q : ℕ) (u : ℕ → ℂ) (s A c w : ℂ) (K : ℝ) :=
  ∀ᶠ Y : ℕ in atTop, q ∣ Y →
    ‖total u s Y - (A + c * (Y:ℂ)^w)‖ ≤ K/(Y:ℝ) * ‖(Y:ℂ)^w‖

theorem cut_expansion {q : ℕ} (hq : 0 < q) (u : ℕ → ℂ) (h1 : u 1 ≠ 0)
    (hp : ∀ i n, u (i+q*n) = u i) {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1)
    (hu : germ (Ico 1 (q+1)) u s 0 = 0 → deriv (germ (Ico 1 (q+1)) u s) 0 = 0) :
    ∃ w : ℂ, GoodOrder s w ∧ ∃ A c : ℂ, c ≠ 0 ∧ ∃ K : ℝ, 0 < K ∧ CutModel q u s A c w K := by
  let U := Ico 1 (q+1)
  have hx : ¬∀ᶠ z in 𝓝 0, germ U u s z = 0 :=
    fun h => h1 (germ_independent U u hl h 1 (by simp [U,hq]))
  obtain ⟨d,g,hg,h0,hf⟩ := (germ_analytic U u s).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hx
  have he : ∀ᶠ z in 𝓝 (0:ℂ), germ U u s z = z^d*g z := by
    filter_upwards [hf] with z hz
    simpa only [sub_zero,smul_eq_mul] using hz
  have hd := zero_one_exclusion q u s g hu hg h0 he
  let w := 1-s-(d:ℂ)
  have hw : GoodOrder s w := by
    by_cases h : d = 0
    · exact Or.inl (by simp [w,h])
    have hj : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    right
    simp only [w,Complex.sub_re,Complex.one_re,Complex.natCast_re]
    linarith
  have hn : w ≠ 0 := by
    intro h
    rcases hw with hw|hw
    · have := congrArg Complex.re (h.symm.trans hw)
      simp only [Complex.zero_re,Complex.sub_re,Complex.one_re] at this
      linarith
    · rw [h,Complex.zero_re] at hw
      linarith
  have hu1 : w.re < 1 := by
    simp only [w,Complex.sub_re,Complex.one_re,Complex.natCast_re]
    linarith [(Nat.cast_nonneg (α:=ℝ) d)]
  obtain ⟨c,hc,K,hK,hi⟩ := increment_model hq w hn hu1 g hg h0
  have hw1 : (w-1).re < 0 := by simp; linarith
  obtain ⟨A,hA⟩ := radial_convergence hq hw1 hK
    (F:=fun n => total u s (q*n) - c * spiral q w n)
    (expand_one_period hq u hp s rfl he hi)
  refine ⟨w,hw,A,c,hc,K,hK,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hA
  filter_upwards [eventually_ge_atTop (q*(N+1))] with Y hY hy
  obtain ⟨n,rfl⟩ := hy
  have ht := (Nat.mul_le_mul_left_iff hq).mp hY
  have h := hN n (by omega)
  rw [spiral_down hq (by omega : 0 < n),norm_mul,invCut,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (↑(q*n):ℝ)),sub_sub,
    add_comm (c*spiral q w n) A] at h
  exact h.trans (le_of_eq (by unfold spiral; ring))

end

end Steps.Inverse
