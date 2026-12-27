import Steps.LocalRadial

/-! A telescoping comparison which is uniform even when the endpoints are
    arbitrarily far apart. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

lemma radial_telescope {P : ℕ → ℂ} {N M : ℕ} (hl : N ≤ M)
    (hs : (∀ n ∈ Ico N M, ‖P n‖ < ‖P (n+1)‖) ∨
          (∀ n ∈ Ico N M, ‖P (n+1)‖ < ‖P n‖)) :
    (∑ n ∈ Ico N M, |‖P (n+1)‖ - ‖P n‖|) = |‖P M‖ - ‖P N‖| := by
  have ht := sum_Ico_sub (fun n => ‖P n‖) hl
  have hu : 0 ≤ ∑ n ∈ Ico N M, |‖P (n+1)‖ - ‖P n‖| :=
    sum_nonneg (fun _ _ => abs_nonneg _)
  apply Eq.trans (abs_of_nonneg hu).symm
  rcases hs with hs|hs
  · rw [← ht]
    exact congrArg abs (sum_congr rfl fun i hi => abs_of_pos (sub_pos.mpr (hs i hi)))
  · rw [← ht, ← abs_neg (∑ i ∈ Ico N M, (‖P (i+1)‖ - ‖P i‖)),← sum_neg_distrib]
    exact congrArg abs (sum_congr rfl fun i hi => abs_of_neg (sub_neg.mpr (hs i hi)))

theorem unequal_cuts {P T : ℕ → ℂ} {c : ℂ} (hc : c ≠ 0)
    {N M : ℕ} (hl : N < M) (hd : ‖P N‖ ≠ ‖P M‖)
    (hs : (∀ n ∈ Ico N M, ‖P n‖ < ‖P (n+1)‖) ∨
          (∀ n ∈ Ico N M, ‖P (n+1)‖ < ‖P n‖))
    (he : ∀ n ∈ Ico N M, ‖T (n+1)-T n-c*(P (n+1)-P n)‖ ≤
      ‖c‖/2 * |‖P (n+1)‖ - ‖P n‖|) :
    T N ≠ T M := by
  intro h
  have H := (norm_sum_le (Ico N M)
    (fun n => T (n+1)-T n-c*(P (n+1)-P n))).trans (sum_le_sum he)
  rw [sum_sub_distrib,← mul_sum,sum_Ico_sub T hl.le,sum_Ico_sub P hl.le,
    ← mul_sum,radial_telescope hl.le hs,h,sub_self,zero_sub,norm_neg,norm_mul] at H
  have hp : 0 < ‖P M - P N‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    fun h' => hd (congrArg norm h'.symm))
  have hq := H.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (P M) (P N))
    (by positivity))
  have ht := mul_pos (norm_pos_iff.mpr hc) hp
  linarith

def spiral (q : ℕ) (w : ℂ) (n : ℕ) := (↑(q*n) : ℂ)^w

lemma spiral_mono {q : ℕ} (hq : 0 < q) {w : ℂ} (hw : w.re ≠ 0) :
    (∀ n m : ℕ, 0 < n → n < m → ‖spiral q w n‖ < ‖spiral q w m‖) ∨
    (∀ n m : ℕ, 0 < n → n < m → ‖spiral q w m‖ < ‖spiral q w n‖) := by
  have hs (n : ℕ) (hn : 0 < n) :
      ‖spiral q w n‖ = (↑(q*n) : ℝ)^w.re := by
    rw [spiral,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  rcases hw.lt_or_gt with he|he
  · right
    intro n m hn h
    rw [hs n hn,hs m (hn.trans h)]
    exact Real.rpow_lt_rpow_of_neg (by positivity) (by exact_mod_cast Nat.mul_lt_mul_of_pos_left h hq) he
  · left
    intro n m hn h
    rw [hs n hn,hs m (hn.trans h)]
    exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.mul_lt_mul_of_pos_left h hq) he

end

end Steps.Inverse
