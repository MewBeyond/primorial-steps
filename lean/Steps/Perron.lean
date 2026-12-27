import Steps.MellinWeight

/-! Summation of the kernel against an absolutely convergent Dirichlet series. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

lemma term_cont (a : ℕ → ℂ) (n : ℕ) : Continuous (fun s => LSeries.term a s n) := by
  by_cases hn : n = 0
  · simp only [hn,LSeries.term_zero]; exact continuous_const
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← cpow_neg]
  exact continuous_const.mul (continuous_id.neg.const_cpow (Or.inl h))

lemma weight_cont {x σ : ℝ} (hx : 0 < x) (hσ : 1/2 ≤ σ) :
    Continuous fun t => weight x (ray σ t) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (weight_diff hx (s:=ray σ t) (by rw [ray_re]; linarith)).continuousAt.comp
    (ray_cont _).continuousAt

lemma weight_int {x σ : ℝ} (hx : 0 < x) (hσ : 1/2 ≤ σ) :
    VerticalIntegrable (weight x) σ := by
  have hi : Integrable fun t => denom (ray σ t) := denom_int hσ
  refine (hi.norm.const_mul (x*x^σ)).mono' (weight_cont hx hσ).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simp [weight_norm hx,ray]

lemma perron_terms {x σ : ℝ} (hx : 0 < x) (hσ : 1/2 ≤ σ) (a : ℕ → ℂ)
    (ha : ∀ s : ℂ, s.re = σ → LSeriesSummable a s) :
    (∑' n, vertical σ (fun s => weight x s * LSeries.term a s n)) =
      vertical σ (fun s => weight x s * LSeries a s) := by
  let G := fun (n : ℕ) (t : ℝ) => weight x (ray σ t) * LSeries.term a (ray σ t) n
  let B := fun (n : ℕ) (t : ℝ) => ‖weight x (ray σ t)‖ * ‖LSeries.term a (σ:ℂ) n‖
  have hm : ∀ n, AEStronglyMeasurable (G n) volume := fun n =>
    ((weight_cont hx hσ).mul ((term_cont a n).comp (ray_cont σ))).aestronglyMeasurable
  have hb : ∀ n, ∀ᵐ t, ‖G n t‖ ≤ B n t := by
    intro n
    exact Eventually.of_forall fun t => by simp [G,B,LSeries.norm_term_eq]
  have hs : Summable (fun n => ‖LSeries.term a (σ:ℂ) n‖) := summable_norm_iff.mpr (ha _ rfl)
  have hi : Integrable fun t => ∑' n, B n t := by
    have hh : Integrable (fun t => weight x (ray σ t)) := weight_int hx hσ
    simp only [B,tsum_mul_left]
    exact hh.norm.mul_const _
  have he : ∀ᵐ t, HasSum (fun n => G n t) (weight x (ray σ t) * LSeries a (ray σ t)) := by
    refine Eventually.of_forall fun t => ?_
    have h : Summable (LSeries.term a (ray σ t)) := ha _ (ray_re σ t)
    exact h.hasSum.mul_left _
  have h := hasSum_integral_of_dominated_convergence B hm hb
    (Eventually.of_forall fun t => hs.mul_left _) hi he
  exact (h.mul_left unitFactor).tsum_eq

def triangular (a : ℕ → ℂ) (N : ℕ) :=
  ∑ n ∈ Finset.Ico 1 (N+1), ((N:ℂ)-n)*a n

theorem perron {σ : ℝ} (hσ : 1/2 ≤ σ) (a : ℕ → ℂ)
    (ha : ∀ s : ℂ, s.re = σ → LSeriesSummable a s) {N : ℕ} (hN : 0 < N) :
    vertical σ (fun s => weight N s * LSeries a s) = triangular a N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [← perron_terms hp hσ a ha]
  simp_rw [coefficient_integral hp hσ]
  rw [tsum_eq_sum (s:=Finset.Ico 1 (N+1))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn,h⟩ := Finset.mem_Ico.mp hn
    rw [if_neg (by omega),max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))]
    push_cast
    rfl
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    have hu : N ≤ n := by simp only [Finset.mem_Ico] at hn; omega
    rw [if_neg hn0,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hu)),ofReal_zero,zero_mul]

end

end Steps.Contour
