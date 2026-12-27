import Steps.OneSide

/-! An explicit second-order bound for the discrete Abel kernel. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

lemma disc_norm {s : ℂ} (hs : s ∈ disc) : ‖s‖ ≤ 2 := by
  have h : ‖s-centerPoint‖ < 3/4 := by simpa [disc,Metric.mem_ball,dist_eq_norm] using hs
  have hv := norm_add_le (s-centerPoint) centerPoint
  rw [sub_add_cancel,centerPoint,Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 5/4)] at hv
  unfold centerPoint at h
  linarith

lemma disc_ne {s : ℂ} (hs : s ∈ disc) : s ≠ 0 := by
  have h := (disc_geometry hs).1
  rintro rfl
  norm_num at h

lemma power_varies {s : ℂ} (hs : s ∈ disc) {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) (↑(n+1) : ℝ)) :
    ‖(x:ℂ)^(-s-1) - (n:ℂ)^(-s-1)‖ ≤ 3 * (n:ℝ)^(-(5/2:ℝ)) := by
  have hs' := (disc_geometry hs).1
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hp : 0 < (n : ℝ) := by linarith
  have hex : -s-1 ≠ 0 := by
    intro h
    have hu := congrArg Complex.re h
    simp at hu
    linarith
  have h3 : ‖-s-1‖ ≤ 3 :=
    (norm_sub_le _ _).trans (by rw [norm_neg,norm_one]; linarith [disc_norm hs])
  let I := Set.Icc (n : ℝ) (↑(n+1) : ℝ)
  have hd : ∀ y ∈ I, HasDerivWithinAt (fun z : ℝ => (z : ℂ)^(-s-1))
      ((-s-1) * (y : ℂ)^(-s-1-1)) I y := by
    intro y hy
    exact (hasDerivAt_ofReal_cpow_const (hp.trans_le hy.1).ne' hex).hasDerivWithinAt
  have hb : ∀ y ∈ I, ‖(-s-1) * (y : ℂ)^(-s-1-1)‖ ≤ 3 * (n:ℝ)^(-(5/2:ℝ)) := by
    intro y hy
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (hp.trans_le hy.1)]
    apply mul_le_mul h3 _ (Real.rpow_nonneg (hp.trans_le hy.1).le _) (by norm_num)
    simp only [Complex.sub_re,Complex.neg_re,Complex.one_re]
    exact (Real.rpow_le_rpow_of_nonpos hp hy.1 (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hn' (by linarith))
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_Icc _ _) (Set.left_mem_Icc.mpr (hx.1.trans hx.2)) hx
  rw [Complex.ofReal_natCast] at hv
  refine hv.trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [Real.norm_eq_abs,abs_le]
  obtain ⟨h,h'⟩ := hx
  push_cast at h'
  constructor <;> linarith

def residual (n : ℕ) (s : ℂ) :=
  if n = 0 then 0 else kernel n s - s * (n : ℂ)^(-s-1)

lemma residual_bound {s : ℂ} (hs : s ∈ disc) {n : ℕ} (hn : n ≠ 0) :
    ‖residual n s‖ ≤ 6 * (n:ℝ)^(-(5/2:ℝ)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let I := Set.Icc (n : ℝ) (↑(n+1) : ℝ)
  let A := s * (n : ℂ)^(-s-1)
  have hu : (n : ℝ) ≤ (↑(n+1) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hd : ∀ x ∈ I, HasDerivWithinAt (fun y : ℝ => (y : ℂ)^(-s) + A * y)
      (-s * (x : ℂ)^(-s-1) + A) I x := by
    intro x hx
    have hr : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x :=
      (hasDerivAt_id' (x:ℂ)).comp_ofReal
    simpa only [mul_one] using ((hasDerivAt_ofReal_cpow_const (hp.trans_le hx.1).ne'
      (neg_ne_zero.mpr (disc_ne hs))).add (hr.const_mul A)).hasDerivWithinAt (s:=I)
  have hb : ∀ x ∈ I, ‖-s * (x : ℂ)^(-s-1) + A‖ ≤ 6 * (n:ℝ)^(-(5/2:ℝ)) := by
    intro x hx
    rw [show -s * (x : ℂ)^(-s-1) + A = -s * ((x : ℂ)^(-s-1) - (n:ℂ)^(-s-1)) by
          unfold A; ring,norm_mul,norm_neg]
    have hh := mul_le_mul (disc_norm hs) (power_varies hs hn hx) (norm_nonneg _) (by norm_num)
    linarith
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_Icc _ _) (Set.right_mem_Icc.mpr hu) (Set.left_mem_Icc.mpr hu)
  simp only [Complex.ofReal_natCast,Complex.ofReal_add,Complex.ofReal_one,Nat.cast_add,Nat.cast_one,
    show (n : ℝ) - ((n : ℝ)+1) = -1 by ring,norm_neg,norm_one,mul_one] at hv
  rw [residual,if_neg hn,kernel,if_neg hn,Nat.cast_add,Nat.cast_one]
  convert hv using 2
  unfold A
  ring

end

end Steps.Inverse
