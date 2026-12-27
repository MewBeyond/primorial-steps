import Steps.Germ

/-! Truncations of a periodic sequence cannot vanish at every complete period. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def total (c : ℕ → ℂ) (s : ℂ) (b : ℕ) := ∑ i ∈ Ico 1 (b+1), c i * (i : ℂ)^(-s)

lemma recip_limit {q : ℕ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => ↑(1 / (↑(q*n) : ℝ) : ℝ)) atTop (𝓝[≠] (0 : ℂ)) := by
  have ht : Tendsto (fun n : ℕ => q*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hq) tendsto_id
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat.comp ht)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact Complex.ofReal_ne_zero.mpr (by positivity)

lemma shifted_cpow (i N : ℕ) (hN : 0 < N) (s : ℂ) :
    (↑(i+N) : ℂ)^(-s) =
      (N : ℂ)^(-s) * (1+(i : ℂ)* ((1 / (N : ℝ) : ℝ) : ℂ))^(-s) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have e := Complex.mul_cpow_ofReal_nonneg (show 0 ≤ (N : ℝ) by positivity)
    (show 0 ≤ (1+(i : ℝ)*(1/N)) by positivity) (-s)
  rw [← Complex.ofReal_mul, show (N : ℝ)*(1+i*(1/(N : ℝ))) = ↑(i+N) by
    push_cast; field_simp; ring] at e
  push_cast at e ⊢
  exact e

theorem complete_period {q : ℕ} (hq : 0 < q) (c : ℕ → ℂ) (hc : c 1 ≠ 0)
    (hper : ∀ i n, c (i+q*n) = c i) {s : ℂ} (hs : 0 < s.re) :
    ∃ b, 0 < b ∧ q ∣ b ∧ total c s b ≠ 0 := by
  by_contra! h
  have ev : ∀ᶠ n : ℕ in atTop, germ (Ico 1 (q+1)) c s ↑(1 / (↑(q*n) : ℝ) : ℝ) = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have ha := h (q*n) (by positivity) (dvd_mul_right q n)
    have hb := h (q*(n+1)) (by positivity) (dvd_mul_right q (n+1))
    unfold total at ha hb
    let f := fun i : ℕ => c i * (i : ℂ)^(-s)
    have hn' : 0 < q*n := by positivity
    have hd := sum_Ico_consecutive f (m:=1) (n:=q*n+1) (k:=q*(n+1)+1)
      (by omega) (by rw [mul_add, mul_one]; omega)
    dsimp only [f] at hd
    rw [ha,hb,zero_add, show q*n+1=1+q*n by omega, show q*(n+1)+1=q+1+q*n by ring,
      ← sum_Ico_add'] at hd
    apply (mul_eq_zero.mp (show (↑(q*n) : ℂ)^(-s) *
        germ (Ico 1 (q+1)) c s ↑(1 / (↑(q*n) : ℝ)) = 0 from ?_)).resolve_left
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn'.ne'))
    · rw [germ,mul_sum,← hd]
      refine sum_congr rfl fun i _ => ?_
      rw [hper,shifted_cpow i (q*n) hn']
      ring
  have he := (germ_analytic (Ico 1 (q+1)) c s).frequently_zero_iff_eventually_zero.mp
    ((recip_limit hq).frequently ev.frequently)
  exact hc (germ_independent _ c hs he 1 (by simp [hq]))

end

end Steps.Inverse
