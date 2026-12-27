import Steps.MeshSplit
import Steps.MeshWindow

/-! Subpower growth is absorbed by the integrable density and an arbitrarily small power of N. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


def multiplier (F : ℂ → ℂ) (σ t : ℝ) := F (ray σ t) / ray σ t

def Dominated (F : ℂ → ℂ) (σ η C : ℝ) :=
  ∀ t, ‖multiplier F σ t‖ ≤ C * density η t * (height t)^(2*η)

variable {σ η C K B a N : ℝ} {F : ℂ → ℂ}

theorem window_bound {v : ℕ → ℂ} {μ : ℂ} (h : Window σ F v μ)
    (hl : 1/2 < σ) (hu : σ ≤ 3) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ Dominated F σ η C := by
  obtain ⟨L,hL,hf⟩ := h.2.2.2 η hη
  refine ⟨3*L,by positivity,fun t => ?_⟩
  have hj := ht_pos t
  have hc := ht_le (s:=ray σ t) (by rw [ray_re]; exact hl.le)
  have hb := hf (ray σ t) (by simp) (by rwa [ray_re])
  rw [ray_im] at hc hb
  have hm : (height t)^η / height t = density η t * (height t)^(2*η) := by
    rw [density,← Real.rpow_add hj,show -(1+η)+2*η=η-1 by ring,
      Real.rpow_sub hj,Real.rpow_one]
  rw [multiplier,norm_div,mul_assoc,← hm,← mul_div_assoc]
  have hp : 0 < ‖ray σ t‖ := by linarith
  rw [div_le_div_iff₀ hp hj]
  exact (mul_le_mul hb hc hj.le (by positivity)).trans_eq (by ring)

def envelope (C η N K A : ℝ) (g : ℝ → ℂ) (t : ℝ) :=
  C * N^(4*η) * (density η t * (12*K*A) + density η t * ‖g t‖^2 / A)

variable {g : ℝ → ℂ}

lemma Dominated.enclose (hd : Dominated F σ η C) (hc : 0 ≤ C)
    (hN : 0 < N) (hK : 1 ≤ K) (hB : 0 < B) (hp : 0 < a) (ha : 1 ≤ N*a)
    (hη : 0 < η) (hu : 2*η ≤ 1)
    (hm : ∀ t, height t * ‖g t‖ ≤ 12*K*B*N) (t : ℝ) :
    ‖multiplier F σ t * g t‖ ≤ envelope C η N K (B*a) g t := by
  have hw := density_pos η t
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (hd t) (norm_nonneg _)).trans ?_
  rw [mul_assoc (C*density η t)]
  refine (mul_le_mul_of_nonneg_left (split_upper hN (ht_pos _) hK hB hp ha hη hu
    (norm_nonneg _) (hm t)) (by positivity)).trans_eq ?_
  unfold envelope
  ring


end

end Steps.Sampling
