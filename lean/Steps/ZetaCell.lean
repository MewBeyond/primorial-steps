import Steps.Region

/-! Euler summation in individual unit intervals. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse DirichletCharacter Finset
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

def cell (n : ℕ) (s : ℂ) := if n = 0 then 0 else
  (s-1) * (n:ℂ)^(-s) + ((↑(n+1):ℂ)^(1-s) - (n:ℂ)^(1-s))

lemma cell_diff (n : ℕ) : Differentiable ℂ (cell n) := by
  intro s
  by_cases hn : n = 0
  · simp only [hn,show cell 0 = fun _ => 0 by ext; simp [cell]]
    exact differentiableAt_const _
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have hp' : (↑(n+1):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hd : DifferentiableAt ℂ (fun s : ℂ => 1-s) s :=
    (differentiableAt_const (1:ℂ)).sub differentiableAt_id
  unfold cell
  simp only [if_neg hn]
  exact ((differentiableAt_id.sub_const _).mul
    (differentiableAt_id.neg.const_cpow (Or.inl hp))).add
      ((hd.const_cpow (Or.inl hp')).sub (hd.const_cpow (Or.inl hp)))

lemma single_varies {s : ℂ} (hs : 1/2 < s.re) {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Icc (n:ℝ) (↑(n+1):ℝ)) :
    ‖(x:ℂ)^(-s)-(n:ℂ)^(-s)‖ ≤ ‖s‖*basis n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let K := Set.Icc (n:ℝ) (↑(n+1):ℝ)
  have h₀ := neg_ne_zero.mpr (re_ne (s:=s) (by linarith))
  have hd : ∀ x ∈ K, HasDerivWithinAt (fun y : ℝ => (y : ℂ)^(-s))
      (-s * (x : ℂ)^(-s-1)) K x := by
    intro y hy
    exact (hasDerivAt_ofReal_cpow_const (hp.trans_le hy.1).ne' h₀).hasDerivWithinAt
  have hb : ∀ y ∈ K, ‖-s*(y:ℂ)^(-s-1)‖ ≤ ‖s‖*basis n := by
    intro y hy
    rw [norm_mul,norm_neg,norm_cpow_eq_rpow_re_of_pos (hp.trans_le hy.1),sub_re,neg_re,one_re]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos hp hy.1 (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn : 1 ≤ (n:ℝ)) (by linarith))) (norm_nonneg _)
  have ht := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
    (Set.left_mem_Icc.mpr (hx.1.trans hx.2)) hx
  rw [ofReal_natCast] at ht
  refine ht.trans (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (basis_nn _)) ?_)
  rw [Real.norm_eq_abs,abs_le]
  obtain ⟨h,h'⟩ := hx
  push_cast at h'
  constructor <;> linarith

lemma cell_bound {s : ℂ} (hs : 1/2 < s.re) (n : ℕ) :
    ‖cell n s‖ ≤ (‖s-1‖*‖s‖) * basis n := by
  by_cases hn : n = 0
  · rw [cell,if_pos hn,norm_zero]
    exact mul_nonneg (by positivity) (basis_nn _)
  by_cases he : s = 1
  · simp [he,cell]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let K := Set.Icc (n:ℝ) (↑(n+1):ℝ)
  let A := (s-1)*(n:ℂ)^(-s)
  have hd : ∀ x ∈ K, HasDerivWithinAt (fun y : ℝ => (y:ℂ)^(1-s) + A*y)
      ((1-s)*(x:ℂ)^(-s)+A) K x := by
    intro x hx
    have hr : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x :=
      (hasDerivAt_id' (x:ℂ)).comp_ofReal
    simpa only [mul_one,show 1-s-1 = -s by ring] using
      ((hasDerivAt_ofReal_cpow_const (hp.trans_le hx.1).ne'
      (sub_ne_zero.mpr (Ne.symm he))).add (hr.const_mul A)).hasDerivWithinAt (s:=K)
  have hb : ∀ x ∈ K, ‖(1-s)*(x:ℂ)^(-s)+A‖ ≤ ‖s-1‖*‖s‖*basis n := by
    intro x hx
    rw [show (1-s)*(x:ℂ)^(-s)+A = -(s-1)*((x:ℂ)^(-s)-(n:ℂ)^(-s)) by
      unfold A; ring,norm_mul,norm_neg,mul_assoc]
    exact mul_le_mul_of_nonneg_left (single_varies hs hn hx) (norm_nonneg _)
  have hu : (n:ℝ) ≤ (↑(n+1):ℝ) := by exact_mod_cast Nat.le_succ n
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
    (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu)
  simp only [ofReal_natCast,ofReal_add,ofReal_one,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_left,norm_one,mul_one] at h
  rw [cell,if_neg hn,Nat.cast_add,Nat.cast_one]
  convert h using 2
  unfold A
  ring

end

end Steps.Contour
