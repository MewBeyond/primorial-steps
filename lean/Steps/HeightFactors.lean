import Steps.RemainingDegree

/-! Two-sided integer height estimates with the exact degree. -/

namespace Steps.Lifting

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors

lemma absolute_height (F : ℤ[X]) (h : F ≠ 0) :
    ∃ A B : ℕ, ∀ᶠ x : ℕ in atTop, x^F.natDegree ≤ A*(F.eval (x:ℤ)).natAbs ∧
      (F.eval (x:ℤ)).natAbs ≤ B*x^F.natDegree := by
  induction F using (measure (fun P : ℤ[X] => P.natDegree)).wf.induction with
  | h F ih =>
    by_cases hh : F.natDegree = 0
    · have he := eq_C_of_natDegree_eq_zero hh
      have hn : F.coeff 0 ≠ 0 := by intro e;rw [e,map_zero] at he;exact h he
      refine ⟨1,(F.coeff 0).natAbs,Eventually.of_forall fun x => ?_⟩
      rw [hh,he,eval_C,pow_zero,one_mul,mul_one]
      exact ⟨Int.natAbs_pos.mpr hn,by simp⟩
    have ht : F.divX.natDegree+1 = F.natDegree := by
      rw [natDegree_divX_eq_natDegree_tsub_one,Nat.sub_add_cancel (by omega)]
    have hg := higher (F := F) (by omega)
    obtain ⟨A,B,hb⟩ := ih F.divX (show F.divX.natDegree < F.natDegree by omega) hg
    obtain ⟨s,hs⟩ := sign_stable _ hg
    refine ⟨2*A,B+(F.coeff 0).natAbs,?_⟩
    filter_upwards [hb,hs,eventually_ge_atTop (2*(F.coeff 0).natAbs+1)] with x hx hs' hn
    have ho := horner F x
    have hl := not_small (F := F) (x := x)
      (right_ne_zero_of_mul (by omega : s*F.divX.eval (x:ℤ) ≠ 0))
    have he : x*(F.divX.eval (x:ℤ)).natAbs =
        (F.eval (x:ℤ) - F.coeff 0).natAbs := by
      rw [ho,add_sub_cancel_right,Int.natAbs_mul,Int.natAbs_natCast]
    rw [← ht,_root_.pow_succ' x]
    constructor
    · have h₁ := Nat.mul_le_mul_left x hx.1
      rw [mul_left_comm,he] at h₁
      refine h₁.trans ?_
      rw [mul_comm 2,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have h₂ := (Int.natAbs_add_le ((x:ℤ)*F.divX.eval (x:ℤ)) (F.coeff 0))
    rw [Int.natAbs_mul,Int.natAbs_natCast,← ho] at h₂
    refine h₂.trans ?_
    rw [add_mul,mul_left_comm B]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hx.2)
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (pow_pos (by omega) _)))

end Steps.Lifting
