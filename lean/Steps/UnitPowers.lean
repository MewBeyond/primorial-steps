import Steps.LargePair

/-! Nonnegative coordinates of powers in a real quadratic order. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

noncomputable def unitPower (D u v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 =>
    let w := unitPower D u v n
    (u*w.1+D*v*w.2,v*w.1+u*w.2)

lemma norm_mul {D u v x y : ℕ} (h : u^2 = 1+D*v^2) (g : x^2 = 1+D*y^2) :
    (u*x+D*v*y)^2 = 1+D*(v*x+u*y)^2 := by
  rw [add_sq,add_sq,mul_pow u,mul_pow v, mul_pow (D*v),mul_pow u,h,g]
  ring

lemma unitPower_norm {D u v : ℕ} (h : u^2 = 1+D*v^2) (j : ℕ) :
    (unitPower D u v j).1^2 = 1+D*(unitPower D u v j).2^2 := by
  induction j with
  | zero => simp [unitPower]
  | succ j ih => exact norm_mul h ih

lemma unitPower_size {D u v : ℕ} (hu : 0 < u) (j : ℕ) :
    1 ≤ (unitPower D u v j).1 ∧ j*v ≤ (unitPower D u v j).2 := by
  induction j with
  | zero => simp [unitPower]
  | succ j ih =>
    rw [unitPower]
    dsimp only
    refine ⟨(Nat.mul_pos hu ih.1).trans_le (Nat.le_add_right _ _),?_⟩
    rw [add_mul,one_mul,add_comm]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ ih.1)
      (ih.2.trans (Nat.le_mul_of_pos_left _ hu))

lemma unitPower_height {D u v w : ℕ} (hd : D ≤ w^2) (j : ℕ) :
    (unitPower D u v j).1+w*(unitPower D u v j).2 ≤ (u+w*v)^j := by
  induction j with
  | zero => simp [unitPower]
  | succ j ih =>
    rw [unitPower,pow_succ']
    dsimp only
    apply le_trans _ (Nat.mul_le_mul_left _ ih)
    nlinarith only [Nat.mul_le_mul_right (v*(unitPower D u v j).2) hd]

end Steps.Spacing
