import Steps.AbelFinite
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! At large real part the analytic transform recovers a product of Dirichlet series. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope

lemma pref_limit {f : ℕ → ℂ} (hf : Summable f) (hz : f 0 = 0) :
    Tendsto (pref f) atTop (𝓝 (∑' n, f n)) := by
  have h := hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine h.congr (fun n => ?_)
  simp [pref,sum_Ico_eq_sub f (show 1 ≤ n+1 by omega),hz]

lemma total_limit {f : ℕ → ℂ} {s : ℂ} (hs : LSeriesSummable f s) :
    Tendsto (total f s) atTop (𝓝 (LSeries f s)) := by
  have he : total f s = pref (LSeries.term f s) := by
    funext n
    unfold total pref
    refine sum_congr rfl fun i hi => ?_
    rw [LSeries.term_of_ne_zero (by have := mem_Ico.mp hi; omega),Complex.cpow_neg,div_eq_mul_inv]
  rw [he]
  exact pref_limit hs (by simp [LSeries.term_def])

variable {τ : Line}

lemma boundary_zero {E : ℕ → ℂ} (h : Beyond τ E) {s : ℂ} (hs : 2 < s.re) :
    Tendsto (fun n : ℕ => E n * (↑(n+1) : ℂ)^(-s)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (h 1 τ.property.2).tendsto_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [norm_mul,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos
    (by exact_mod_cast Nat.succ_pos n),Complex.neg_re]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn : 0 < (n : ℝ))
    (by exact_mod_cast Nat.le_succ n) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hn' (by linarith))

lemma div_limit {j : ℕ} (hj : 0 < j) : Tendsto (fun n => n/j) atTop atTop := by
  rw [tendsto_atTop]
  intro m
  exact (eventually_ge_atTop (m*j)).mono fun _ h => (Nat.le_div_iff_mul_le hj).mpr h

theorem factorization_of_limits {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℕ) (f : ℕ → ℂ)
    (μ : ℂ) {s : ℂ} (hx : 1 < s.re)
    (ht : Summable fun n => err (combined χ b f) μ n * kernel n s)
    (hz : Tendsto (fun n : ℕ => err (combined χ b f) μ n * (↑(n+1) : ℂ)^(-s))
      atTop (𝓝 0))
    (hf : LSeriesSummable f s) :
    transform (err (combined χ b f) μ) s + μ * riemannZeta s =
      truncation χ b s * LSeries f s := by
  have hl := pref_limit ht (by simp [kernel])
  have hr : Tendsto
      (fun N => ∑ j ∈ units b, χ j * (j : ℂ)^(-s) * total f s (N/j))
      atTop (𝓝 (truncation χ b s * LSeries f s)) := by
    rw [truncation,sum_mul]
    apply tendsto_finset_sum
    intro j hj
    exact tendsto_const_nhds.mul ((total_limit hf).comp (div_limit (mem_units.mp hj).1))
  have h1 := total_limit (LSeriesSummable_one_iff.mpr hx)
  rw [LSeries_one_eq_riemannZeta hx] at h1
  have h2 := (hr.sub (tendsto_const_nhds (x:=μ) |>.mul h1)).sub hz
  rw [sub_zero] at h2
  apply eq_sub_iff_add_eq.mp
  exact tendsto_nhds_unique hl (h2.congr (fun n =>
    (finite_transform χ b f μ s n).symm))

theorem factorization {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℕ) (f : ℕ → ℂ)
    (μ : ℂ) (he : Beyond τ (err (combined χ b f) μ)) {s : ℂ} (hs : 2 < s.re)
    (hf : LSeriesSummable f s) :
    transform (err (combined χ b f) μ) s + μ * riemannZeta s =
      truncation χ b s * LSeries f s := by
  exact factorization_of_limits χ b f μ (by linarith)
    (kernel_summable he (show τ.val < s.re by linarith [τ.property.2])) (boundary_zero he hs) hf

end

end Steps.Inverse
