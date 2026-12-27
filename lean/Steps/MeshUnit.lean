import Steps.MeshPacket
import Steps.DifferenceKernel

/-! The unit average realizes the exact difference of two integrated Perron weights. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


def delta (n : ℕ) (s : ℂ) := Steps.Contour.weight ((n:ℝ)+1) s - Steps.Contour.weight n s

def polePacket (x y : ℕ) (s : ℂ) := s * (delta x s - delta y s)

variable {N : ℕ} {x y : ℕ → ℕ} {σ K e : ℝ}

lemma node_translate {n : ℕ} (hn : 0 < n) (σ t : ℝ) :
    Continuous (fun u => node σ ((n:ℝ) + clipU u) t) :=
  (node_joint σ hn).comp (continuous_const.prodMk continuous_id)

lemma unit_node {n : ℕ} (hn : 0 < n) (hs : 0 < σ) (t : ℝ) :
    (∫ u in Iu, node σ ((n:ℝ)+clipU u) t) = ray σ t * delta n (ray σ t) := by
  let s := ray σ t
  have hr : 0 < s.re := by rwa [show s.re = σ from ray_re _ _]
  let f := fun u : ℝ => s * Steps.Contour.weight ((n:ℝ)+u) s
  have hd (u) (hu : u ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt f (node σ ((n:ℝ)+clipU u) t) u := by
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hp : 0 < (n:ℝ)+u := add_pos_of_pos_of_nonneg (by positivity) hu.1
    rw [clipU,max_eq_right hu.1,min_eq_right hu.2,node_cpow σ hp]
    have h₁ := (weight_deriv hp hr).scomp u ((hasDerivAt_id' u).const_add (n:ℝ))
    have h₂ := h₁.const_mul s
    rw [one_smul, mul_div_cancel₀ _ (re_ne hr)] at h₂
    exact h₂
  rw [Iu,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((node_translate hn σ t).intervalIntegrable _ _)]
  simp only [f,add_zero,delta,mul_sub,s]

lemma unit_pair {i : ℕ} (hx : 0 < x i) (hy : 0 < y i) (hs : 0 < σ) (t : ℝ) :
    (∫ u in Iu, node σ (moveBy x u i) t - node σ (moveBy y u i) t) =
      polePacket (x i) (y i) (ray σ t) := by
  unfold moveBy
  rw [integral_sub (unit_int (node_translate hx σ t)) (unit_int (node_translate hy σ t)),
    unit_node hx hs,unit_node hy hs,polePacket,mul_sub]

lemma Grid.as_sum (h : Grid N K e x y) (hN : 0 < N) (hs : 0 < σ) (c : ℕ → ℂ) (t : ℝ) :
    blend (testField N σ x y c) t =
      ∑ i ∈ blocks N, c i * polePacket (x i) (y i) (ray σ t) := by
  have hi (i : ℕ) (hi : i ∈ blocks N) :
      Integrable (fun u => c i * (node σ (moveBy x u i) t - node σ (moveBy y u i) t))
        (volume.restrict Iu) := by
    obtain ⟨hx,hy,_⟩ := h.1 i hi
    exact (unit_int ((node_translate (hx.pos hN) σ t).sub
      (node_translate (hy.pos hN) σ t))).const_mul _
  unfold blend testField packetSum
  rw [integral_finset_sum _ hi]
  refine sum_congr rfl fun i h' => ?_
  obtain ⟨hx,hy,_⟩ := h.1 i h'
  rw [integral_const_mul,unit_pair (hx.pos hN) (hy.pos hN) hs]


end

end Steps.Sampling
