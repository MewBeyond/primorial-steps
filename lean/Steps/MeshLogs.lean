import Steps.MeshGram

/-! Explicit comparison of logarithmic separations with ordinary distances. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section

lemma log_interval {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y-x ≤ y*(Real.log y-Real.log x) ∧ x*(Real.log y-Real.log x) ≤ y-x := by
  have hy := hx.trans_le hxy
  have hh {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
      v*(Real.log u-Real.log v) ≤ u-v := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne',le_sub_iff_add_le,le_div_iff₀ hv] at h
    linarith
  exact ⟨by linarith [hh hx hy],hh hy hx⟩

lemma log_dist {x y m M : ℝ} (hm : 0 < m)
    (hx : m ≤ x) (hy : m ≤ y) (hx' : x ≤ M) (hy' : y ≤ M) :
    m*|Real.log x-Real.log y| ≤ |x-y| ∧ |x-y| ≤ M*|Real.log x-Real.log y| := by
  have h {a b : ℝ} (ha : m ≤ a) (hb : b ≤ M) (hab : a ≤ b) :
      m*|Real.log b-Real.log a| ≤ |b-a| ∧ |b-a| ≤ M*|Real.log b-Real.log a| := by
    have hp := hm.trans_le ha
    have ht := sub_nonneg.mpr (Real.log_le_log hp hab)
    obtain ⟨hl,hu⟩ := log_interval hp hab
    rw [abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr hab)]
    exact ⟨(mul_le_mul_of_nonneg_right ha ht).trans hu,
      hl.trans (mul_le_mul_of_nonneg_right hb ht)⟩
  rcases le_total y x with hh|hh
  · exact h hy hx' hh
  rw [abs_sub_comm (Real.log x),abs_sub_comm x]
  exact h hx hy' hh

def Inside (N K x : ℝ) := N/2 ≤ x ∧ x ≤ K*N

lemma Inside.pos {N K x : ℝ} (hx : Inside N K x) (hN : 0 < N) : 0 < x :=
  (half_pos hN).trans_le hx.1

lemma relative_log {x y z N K e : ℝ} (hN : 0 < N) (he : 0 ≤ e)
    (hx : Inside N K x) (hy : Inside N K y) (hz : Inside N K z)
    (hxy : |x-y| ≤ N*e^2) (hxz : N*e ≤ |x-z|) :
    |(Real.log x-Real.log z)-(Real.log y-Real.log z)| ≤
         2*K*e * |Real.log x-Real.log z| := by
  have hp := (log_dist (half_pos hN) hx.1 hy.1 hx.2 hy.2).1.trans hxy
  have hu := hxz.trans (log_dist (half_pos hN) hx.1 hz.1 hx.2 hz.2).2
  rw [sub_sub_sub_cancel_right]
  apply le_of_mul_le_mul_left _ hN
  linarith only [hp,mul_le_mul_of_nonneg_left hu he]

end

end Steps.Sampling
