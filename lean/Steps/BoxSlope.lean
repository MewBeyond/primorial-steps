import Steps.BoxMixed

/-! A rational slope correction in the first three of the four ordinate columns. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {a b X T U V W D A C : ℤ}

def tilt (D A C : ℤ) (i j : ℕ) :=
  if 4 ≤ j ∧ j < 7 then
    (if i=j then D else 0)+(if i=j-3 then A else 0)+(if i=j-4 then C else 0)
  else if i=j then 1 else 0

def tiltMatrix (D A C : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => tilt D A C i.val j.val

lemma det_tilt (D A C : ℤ) : (tiltMatrix D A C).det = D^3 := by
  have ht : (tiltMatrix D A C).BlockTriangular id := by
    intro i j hij
    change j.val < i.val at hij
    simp [tiltMatrix,tilt,show i.val ≠ j.val by omega,show i.val ≠ j.val-3 by omega,
      show i.val ≠ j.val-4 by omega]
  rw [Matrix.det_of_upperTriangular ht]
  norm_num [tiltMatrix,tilt,Fin.prod_univ_succ]
  ring

def tilted (x t D A C : ℤ) (j : ℕ) :=
  if j < 7 then entry x (D*t+A*x+C) j else entry x t j

lemma tilt_step (x t D A C : ℤ) {j : ℕ} (hj : j < 8) :
    ∑ i ∈ range 8, entry x t i*tilt D A C i j = tilted x t D A C j := by
  by_cases hc : 4 ≤ j ∧ j < 7
  · have h₀ : ¬j < 4 := by omega
    simp only [tilt,if_pos hc,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',
      mem_range,if_pos hj,if_pos (show j-3 < 8 by omega),if_pos (show j-4 < 8 by omega)]
    rw [tilted,if_pos hc.2]
    simp only [entry,if_neg h₀,if_pos (show j-3 < 4 by omega),
      if_pos (show j-4 < 4 by omega)]
    rw [show j-3=j-4+1 by omega,pow_succ]
    ring
  by_cases hl : j < 7
  · simp [tilt,mul_ite,hj,tilted,hl,entry,show j < 4 by omega]
  simp [tilt,mul_ite,hj,tilted,hl]

lemma tilt_bound {x t : ℤ} (hx : |x| ≤ U) (hy : |t| ≤ V)
    (ht : |D*t+A*x+C| ≤ W) (j : ℕ) :
    |tilted x t D A C j| ≤ (if j < 7 then entry U W j else entry U V j) := by
  unfold tilted entry
  split_ifs
  all_goals first
    | rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hx _
    | rw [abs_mul,abs_pow];exact mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg _) hx _)
        (by positivity) ((abs_nonneg _).trans hy)
    | rw [abs_mul,abs_pow];exact mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) hx _)
        (by positivity) ((abs_nonneg _).trans ht)


end

end Steps.Box
