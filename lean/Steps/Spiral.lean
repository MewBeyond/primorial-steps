import Steps.BlockNonzero
import Steps.UnequalCuts

/-! Compare a full period to a difference of powers at the two endpoints. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def invCut (q n : ℕ) : ℂ := ↑(1 / (↑(q*n) : ℝ) : ℝ)

lemma spiral_delta {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (w : ℂ) :
    spiral q w (n+1) - spiral q w n = spiral q w n * inc q w (invCut q n) := by
  rw [inc,mul_sub,mul_one]
  apply congrArg (fun z => z - spiral q w n)
  unfold spiral
  rw [Nat.mul_succ,add_comm (q*n) q]
  simpa only [neg_neg,invCut] using shifted_cpow q (q*n) (Nat.mul_pos hq hn) (-w)

lemma radius_complex {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (w : ℂ) :
    (↑‖spiral q w n‖ : ℂ) = spiral q w.re n := by
  unfold spiral
  have hp : 0 < (↑(q*n) : ℝ) := by positivity
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp,
      Complex.ofReal_cpow hp.le]

lemma radius_delta {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (w : ℂ) :
    |‖spiral q w (n+1)‖ - ‖spiral q w n‖| =
      ‖spiral q w n‖ * ‖inc q w.re (invCut q n)‖ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    radius_complex hq (Nat.succ_pos n) w,radius_complex hq hn w,
    spiral_delta hq hn (w.re : ℂ),norm_mul,← radius_complex hq hn w]
  simp

lemma transfer_power {q n d : ℕ} (hq : 0 < q) (hn : 0 < n) (s : ℂ) :
    (↑(q*n) : ℂ)^(-s) * (invCut q n)^d =
      spiral q (1-s-d) n * invCut q n := by
  have h : (↑(q*n) : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hq hn).ne'
  have hx : invCut q n = (↑(q*n) : ℂ)⁻¹ := by simp [invCut]
  rw [hx,spiral,show 1-s-(d:ℂ) = -s + 1 - d by ring,
      Complex.cpow_sub _ _ h,Complex.cpow_add _ _ h,Complex.cpow_one,
      Complex.cpow_natCast,inv_pow]
  field_simp

lemma period_delta {q : ℕ} (hq : 0 < q) (u : ℕ → ℂ) (hp : ∀ i n, u (i+q*n) = u i)
    (s : ℂ) {n : ℕ} (hn : 0 < n) :
    total u s (q*(n+1)) - total u s (q*n) =
      (↑(q*n) : ℂ)^(-s) * germ (Ico 1 (q+1)) u s (invCut q n) := by
  let f := fun i : ℕ => u i * (i : ℂ)^(-s)
  have h := sum_Ico_consecutive f (m:=1) (n:=q*n+1) (k:=q*(n+1)+1)
    (by omega) (by rw [Nat.mul_succ]; omega)
  dsimp only [f] at h
  rw [total,total,← h,add_sub_cancel_left,show q*n+1=1+q*n by omega,
    show q*(n+1)+1=q+1+q*n by ring,← sum_Ico_add',germ,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hp,shifted_cpow i (q*n) (Nat.mul_pos hq hn),invCut]
  ring

end

end Steps.Inverse
