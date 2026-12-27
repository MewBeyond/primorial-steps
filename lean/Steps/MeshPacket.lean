import Steps.MeshGrid

/-! The packet of shifted powers is continuous and uniformly bounded. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


def testField (N : ℕ) (σ : ℝ) (x y : ℕ → ℕ) (c : ℕ → ℂ) (t u : ℝ) :=
  packetSum N σ (moveBy x u) (moveBy y u) c t

variable {N : ℕ} {σ K e η : ℝ} {x y : ℕ → ℕ} {c : ℕ → ℂ}

lemma node_joint (σ : ℝ) {n : ℕ} (hn : 0 < n) :
    Continuous (fun p : ℝ × ℝ => node σ ((n:ℝ)+clipU p.2) p.1) := by
  have hp (p : ℝ × ℝ) : (n:ℝ)+clipU p.2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (by positivity) (clipU_mem _).1).ne'
  have hg : Continuous (fun p : ℝ × ℝ => (n:ℝ)+clipU p.2) := by fun_prop
  exact (continuous_ofReal.comp (hg.rpow_const fun p => Or.inl (hp p))).mul
    (continuous_wave.comp ((hg.log hp).mul continuous_fst))

lemma Grid.cont (h : Grid N K e x y) (hN : 0 < N) (σ : ℝ) (c : ℕ → ℂ) :
    Continuous (Function.uncurry (testField N σ x y c)) := by
  unfold Function.uncurry testField packetSum
  refine continuous_finset_sum _ fun i hi => ?_
  obtain ⟨hx,hy,_⟩ := h.1 i hi
  exact continuous_const.mul ((node_joint σ (hx.pos hN)).sub (node_joint σ (hy.pos hN)))

lemma Grid.bound (h : Grid N K e x y) (hN : 0 < N) (hs : 0 < σ)
    (hc : ∀ i ∈ blocks N, ‖c i‖ ≤ 1) (t u : ℝ) :
    ‖testField N σ x y c t u‖ ≤ 2*budget N σ K := by
  have hn : 0 < (N:ℝ) := by positivity
  unfold testField packetSum
  refine (norm_sum_le _ _).trans ?_
  have hh (i) (hi : i ∈ blocks N) :
      ‖c i * (node σ (moveBy x u i) t - node σ (moveBy y u i) t)‖ ≤
        (K*N)^σ+(K*N)^σ := by
    obtain ⟨hx,hy,_⟩ := (h.mesh u).1 i hi
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hc _ hi)).trans
      ((norm_sub_le _ _).trans ?_)
    rw [node_norm σ (hx.pos hn).le,node_norm σ (hy.pos hn).le]
    exact add_le_add (hx.upper hn hs.le) (hy.upper hn hs.le)
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_const,card_blocks,nsmul_eq_mul,budget]
  ring

theorem Grid.blend_bound (h : Grid N K e x y) (hη : 0 < η) (hs : 0 < σ) (hu : σ ≤ 2)
    (hN : 0 < N) (hK : 1 ≤ K) (hp : 0 ≤ e) (he : e ≤ 1) (ht : 1 ≤ (N:ℝ)*e)
    (hc : ∀ i ∈ blocks N, ‖c i‖ ≤ 1) :
    Integrable (fun t => density η t * ‖blend (testField N σ x y c) t‖^2) ∧
      squareMass η (blend (testField N σ x y c)) ≤ allowance N η σ K e :=
  blend_energy hη (h.cont hN σ c) (h.bound hN hs hc)
    (fun u => (h.mesh u).energy hη hs hu hN hK hp he ht hc)


end

end Steps.Sampling
