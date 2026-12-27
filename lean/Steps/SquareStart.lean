import Steps.SquareSpacing

/-! The start has vanishing endpoint constant from length four on. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma square_fourth : ReverseBuild 4 2 true := by
  refine ⟨12,by decide,fun B hB => ?_⟩
  let a := 11^(4*B+1)
  obtain ⟨u,v,he,hv,_,hd⟩ := lift11 (8*B+1)
  let b := 3*v^2-1
  have hv' : 1 ≤ v^2 := Nat.pow_pos hv
  have hb : 2 ≤ b := by unfold b;omega
  have ha : 4*B+2 ≤ a^2 := square_bonus (by decide)
  have hh : b+1=3*v^2 := by unfold b;omega
  have hq : a^2 ∣ 2+3*b := by
    have hu : a^2 ∣ 3*v-1 := by
      unfold a
      rw [← pow_mul,show (4*B+1)*2=8*B+1+1 by omega]
      exact (Nat.modEq_iff_dvd' (by omega)).mp hd.symm
    rw [show 2+3*b=(3*v-1)*(3*v+1) by
      have := congrArg (fun z => z*(3*v+1)) (Nat.sub_add_cancel (by omega : 1 ≤ 3*v))
      nlinarith only [this,hh]]
    exact dvd_mul_of_dvd_left hu _
  obtain ⟨T,hT⟩ := hq
  have ht : 0 < T := Nat.pos_of_mul_pos_left (by omega : 0 < a^2*T)
  have hs := Nat.le_mul_of_pos_right (a^2) ht
  have hu := Nat.mul_le_mul_right T ha
  rw [add_mul,mul_assoc] at hu
  refine ⟨b,6*T,by omega,by positivity,?_,?_⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · rw [show (6*T)^2*(2+0*b)=2^3*(3*T)^2 by ring]
      exact full_mul (full_pow_more (by decide) (by decide)) (full_power (by positivity))
    · rw [one_mul,show 2+b=u^2 by omega]
      exact full_mul (full_power (by positivity)) (full_power (by nlinarith))
    · rw [show 2+2*b=6*v^2 by omega,
        show (6*T)^2*(6*v^2)=6^3*(T*v)^2 by ring]
      exact full_mul (full_pow_more (by decide) (by decide)) (full_power (by positivity))
    rw [hT,show (6*T)^2*(a^2*T)=(6*a)^2*T^3 by ring]
    exact full_mul (full_power (by unfold a;positivity)) (full_pow_more ht (by decide))
  change B*(6*T)^1 ≤ 12*b^1
  rw [pow_one,pow_one,mul_left_comm]
  omega

theorem square_start_gain {m : ℕ} (hm : 4 ≤ m) :
    Improves m 2 start (rev m 2) (finish (rev m 2) 2) := by
  apply ReverseBuild.improves (by omega) le_rfl
  induction m,hm using Nat.le_induction with
  | base => exact square_fourth
  | succ m hm ih => exact ih.extend (by omega)

end Steps.Spacing
