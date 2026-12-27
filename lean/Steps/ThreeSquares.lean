import Steps.SquareStart

/-! At length three the negative norm equation gives a bounded constant. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma negative_norm (B : ℕ) :
    ∃ z w : ℕ, B+2 ≤ z ∧ 0 < w ∧ z^2+1=125*w^2 := by
  induction B with
  | zero => exact ⟨682,61,by decide,by decide,by decide⟩
  | succ B ih =>
    obtain ⟨z,w,hz,hw,he⟩ := ih
    refine ⟨930249*z+125*83204*w,83204*z+930249*w,by omega,by omega,?_⟩
    nlinarith only [he]

theorem three_difference : Attains 3 2 difference (num 3 2) (width 3 2) := by
  refine ⟨16,by decide,fun B _ => ?_⟩
  obtain ⟨z,w,hz,hw,he⟩ := negative_norm B
  have hp : 0 < z-1 := by omega
  have hq := Nat.sub_add_cancel (by omega : 1 ≤ z)
  have hm : (z-1)^2+2*z=125*w^2 := by nlinarith [congrArg (fun t => t^2) hq]
  have ht : top 3 ((z-1)^2) (2*z)=(z+1)^2 := by
    change (z-1)^2+2*(2*z)=(z+1)^2
    nlinarith
  refine ⟨(z-1)^2,2*z,by positivity,by omega,by rw [ht];nlinarith,?_,?_⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · rw [zero_mul,add_zero]
      exact full_power hp
    · rw [one_mul,hm]
      exact full_mul (full_pow_more (by decide : 0 < 5) (by decide : 2 ≤ 3)) (full_power hw)
    rw [show (z-1)^2+2*(2*z)=(z+1)^2 from ht]
    exact full_power (by omega)
  rw [ht]
  change (2*z)^4 ≤ 16*((z+1)^2)^2
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Steps.Spacing
