import Steps.MeshUnit

/-! At high frequencies the finite difference retains one factor of decay. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


lemma weight_high {x X : ℝ} (hx : 0 < x) (hu : x ≤ X) {s : ℂ} (hs : 0 < s.re) :
    height s.im * ‖s * Steps.Contour.weight x s‖ ≤ 3*X*X^s.re := by
  have hn := re_ne hs
  have he : s * Steps.Contour.weight x s = (x:ℂ)*(x:ℂ)^s/(s+1) := by
    rw [Steps.Contour.weight,denom]
    have h1 := re_add_ne hs
    field_simp
  have hh := ht_le (show 1/2 ≤ (s+1).re by simp; linarith)
  rw [add_im,one_im,add_zero] at hh
  have hg := norm_pos_iff.mpr (re_add_ne hs)
  have hp := hx.trans_le hu
  rw [he,norm_div,norm_mul,Complex.norm_of_nonneg hx.le,norm_cpow_eq_rpow_re_of_pos hx,
    ← mul_div_assoc,div_le_iff₀ hg]
  refine (mul_le_mul hh (mul_le_mul hu (Real.rpow_le_rpow hx.le hu hs.le) (by positivity)
    hp.le) (by positivity) (by positivity)).trans_eq ?_
  ring

variable {N : ℕ} {K e σ : ℝ} {x y : ℕ → ℕ} {c : ℕ → ℂ}

lemma high_delta {n : ℕ} (hN : 0 < N) (hx : FitsBox N K n) {s : ℂ} (hs : 0 < s.re) :
    height s.im * ‖s * delta n s‖ ≤ 6*(K*N)*(K*N)^s.re := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hx.pos hN
  rw [delta,mul_sub]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (ht_pos _).le).trans ?_
  rw [mul_add]
  exact (add_le_add (weight_high (by positivity) hx.2 hs)
    (weight_high (X:=K*N) hp (by linarith [hx.2]) hs)).trans_eq (by ring)

lemma high_pair {n m : ℕ} (hN : 0 < N) (hx : FitsBox N K n) (hy : FitsBox N K m)
    {s : ℂ} (hs : 0 < s.re) :
    height s.im * ‖polePacket n m s‖ ≤ 12*(K*N)*(K*N)^s.re := by
  rw [polePacket,mul_sub]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (ht_pos _).le).trans ?_
  rw [mul_add]
  exact (add_le_add (high_delta hN hx hs) (high_delta hN hy hs)).trans_eq (by ring)

lemma Grid.high (h : Grid N K e x y) (hN : 0 < N) (hs : 0 < σ)
    (hc : ∀ i ∈ blocks N, ‖c i‖ ≤ 1) (t : ℝ) :
    height t * ‖blend (testField N σ x y c) t‖ ≤ 12*K*budget N σ K*N := by
  rw [h.as_sum hN hs]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (ht_pos _).le).trans ?_
  rw [mul_sum]
  have hh (i) (hi : i ∈ blocks N) :
      height t * ‖c i * polePacket (x i) (y i) (ray σ t)‖ ≤ 12*(K*N)*(K*N)^σ := by
    obtain ⟨hx,hy,_⟩ := h.1 _ hi
    have hv := high_pair hN hx hy (s:=ray σ t) (by rwa [ray_re])
    rw [ray_re,ray_im] at hv
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (hc _ hi)) (ht_pos _).le).trans hv
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_blocks,budget]
  ring


end

end Steps.Sampling
