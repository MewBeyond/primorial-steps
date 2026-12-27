import Steps.MeshCount

/-! A uniform weighted mean-square estimate for arbitrary test phases. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section

variable {N : ℕ} {η σ K e : ℝ} {x y : ℕ → ℝ}

lemma Mesh.entry (h : Mesh N K e x y) (hη : 0 < η) (hs : 0 < σ) (hu : σ ≤ 2)
    (hN : 0 < N) (hK : 1 ≤ K) (hp : 0 ≤ e) (he : e ≤ 1)
    {i j : ℕ} (hi : i ∈ blocks N) (hj : j ∈ blocks N) :
    ‖four η σ (x i) (y i) (x j) (y j)‖ ≤
      (16+8*K)*e*((K*N)^σ)^2*volumeW η +
      if |(i:ℝ)-j| ≤ 2*(N:ℝ)*e then 4*((K*N)^σ)^2*volumeW η else 0 := by
  have h0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have hm := volumeW_nn η
  have hk := zero_lt_one.trans_le hK
  obtain ⟨hx,hy,hxy⟩ := h.1 _ hi
  obtain ⟨hz,hw,_⟩ := h.1 _ hj
  unfold four
  apply (norm_sub_le _ _).trans
  split
  next =>
    exact (add_le_add (gram_near hη hs h0 hx hy hz)
      (gram_near hη hs h0 hx hy hw)).trans
        (le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring)))
  next h' =>
    obtain ⟨h1,h2⟩ := h.far hp he hi hj (lt_of_not_ge h')
    exact (add_le_add (gram_far hη hs hu h0 hK hp he hx hy hz hxy h1)
      (gram_far hη hs hu h0 hK hp he hx hy hw hxy h2)).trans_eq (by ring)

def budget (N : ℕ) (σ K : ℝ) := (N:ℝ)*(K*N)^σ

def allowance (N : ℕ) (η σ K e : ℝ) :=
  44*K*volumeW η*(budget N σ K)^2*e

theorem Mesh.energy (h : Mesh N K e x y) (hη : 0 < η) (hs : 0 < σ) (hu : σ ≤ 2)
    (hN : 0 < N) (hK : 1 ≤ K) (hp : 0 ≤ e) (he : e ≤ 1) (ht : 1 ≤ (N:ℝ)*e)
    {c : ℕ → ℂ} (hc : ∀ i ∈ blocks N, ‖c i‖ ≤ 1) :
    squareMass η (packetSum N σ x y c) ≤ allowance N η σ K e := by
  have hM := volumeW_nn η
  have hk := zero_lt_one.trans_le hK
  let A := ((K*N)^σ)^2*volumeW η
  have ha : 0 ≤ A := by unfold A; positivity
  have hr (i) (hi : i ∈ blocks N) :
      (∑ j ∈ blocks N, ‖four η σ (x i) (y i) (x j) (y j)‖) ≤ 44*K*N*e*A := by
    refine (sum_le_sum (s:=blocks N) fun _ hj =>
      h.entry hη hs hu hN hK hp he hi hj).trans ?_
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_blocks,
      nsmul_eq_mul,nsmul_eq_mul]
    have hh := mul_le_mul_of_nonneg_right (close_count N i ht) (show 0 ≤ 4*A by positivity)
    unfold closeBlock at hh
    have h' : 0 ≤ (K-1)*N*e*A := by
      have : 0 ≤ K-1 := by linarith
      positivity
    unfold A at hh h' ⊢
    linarith only [hh,h']
  refine (row_bound hη σ x y hc).trans ((sum_le_sum hr).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_blocks]
  exact le_of_eq (by unfold A allowance budget; ring)

end

end Steps.Sampling
