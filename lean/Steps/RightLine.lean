import Steps.PoleIntegral
import Steps.AbelFinite

/-! Unsmoothing on consecutive integers is an exact finite difference. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Finset Steps.Inverse

def regularSum (a : ℕ → ℂ) (μ : ℂ) (N : ℕ) :=
  triangular a N - μ * (((N:ℂ)-1)^2/2)

lemma right_line {F : ℂ → ℂ} {a : ℕ → ℂ} {μ : ℂ}
    (ha : ∀ s : ℂ, s.re = 3 → LSeriesSummable a s)
    (he : ∀ s : ℂ, s.re = 3 → F s = LSeries a s - μ/(s-1))
    {N : ℕ} (hN : 0 < N) (hi : VerticalIntegrable (fun s => weight N s * F s) 3) :
    vertical 3 (fun s => weight N s * F s) = regularSum a μ N := by
  have hp : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hq,hr⟩ := pole_formula hp
  have hg : VerticalIntegrable (fun s => μ * (weight N s / (s-1))) 3 :=
    Integrable.const_mul hq _
  have hf : VerticalIntegrable (fun s => weight N s * LSeries a s) 3 := by
    refine vertical_int_congr (g:=fun s => weight N s * F s + μ * (weight N s / (s-1)))
      ?_ (Integrable.add hi hg)
    intro s hs
    dsimp only
    rw [he s hs]
    ring
  have hu : ∀ s : ℂ, s.re = 3 → weight N s * F s =
      weight N s * LSeries a s - μ * (weight N s / (s-1)) := by
    intro s hs
    rw [he s hs]
    ring
  rw [vertical_congr hu,vertical_sub hf hg,vertical_mul,hr,perron (by norm_num) a ha hN,
    regularSum,ofReal_natCast]

lemma triangular_step (a : ℕ → ℂ) (N : ℕ) :
    triangular a (N+1) - triangular a N = pref a N := by
  unfold triangular pref
  rw [sum_Ico_succ_top (by omega : 1 ≤ N+1),sub_self,zero_mul,add_zero,← sum_sub_distrib]
  exact sum_congr rfl (by intros; push_cast; ring)

lemma finite_difference (a : ℕ → ℂ) (μ : ℂ) (N : ℕ) :
    regularSum a μ (N+1) - regularSum a μ N = pref a N - μ * N + μ / 2 := by
  rw [regularSum,regularSum,← triangular_step]
  push_cast
  ring

end

end Steps.Contour
