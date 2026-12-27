import Steps.SquareDigits

/-! The endpoint constant for the difference tends to zero from length four on. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma square_bonus {B p : ℕ} (hp : 2 ≤ p) :
    4*B+2 ≤ (p^(4*B+1))^2 := by
  rw [← pow_mul]
  exact (show 4*B+2 ≤ (4*B+1)*2 by omega).trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _))

lemma square_third : Build 3 2 1 := by
  intro B hB
  let a := 5^(4*B+1)
  obtain ⟨u,v,he,hv,_,_,hd⟩ := lift5 (8*B+1)
  let x := 8*v^2
  have hp : 0 < x := by unfold x;positivity
  have ha : 4*B+2 ≤ a^2 := square_bonus (by decide)
  have hh : u^2=x+1 := by unfold x;omega
  have hq : a^2 ∣ x+2 := by
    unfold a
    rwa [← pow_mul,show (4*B+1)*2=8*B+1+1 by omega,show x+2=u^2+1 by omega]
  obtain ⟨T,hT⟩ := hq
  have ht : 0 < T := Nat.pos_of_mul_pos_left (by omega : 0 < a^2*T)
  have hs := Nat.le_mul_of_pos_right (a^2) ht
  have hu := Nat.mul_le_mul_right T ha
  rw [add_mul,mul_assoc] at hu
  refine ⟨x,T,by omega,ht,?_,?_⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · rw [zero_mul,add_zero]
      exact full_mul (full_power ht)
        (full_mul (full_pow_more (by decide : 0 < 2) (by decide : 2 ≤ 3)) (full_power hv))
    · rw [one_mul,← hh]
      exact full_mul (full_power ht) (full_power (by nlinarith))
    rw [mul_one,hT,mul_left_comm,← pow_succ]
    exact full_mul (full_power (by unfold a;positivity)) (full_pow_more ht (by decide))
  change B*T^1 ≤ x^1
  rw [pow_one,pow_one]
  omega

theorem square_difference {m : ℕ} (hm : 4 ≤ m) :
    Improves m 2 difference (num m 2) (width m 2) := by
  intro B hB
  obtain ⟨N,d,hn,hd,hr,hh⟩ :=
    (square_third.more (by decide) (by omega : 3 ≤ m)).fast (by decide) (by decide) B hB
  refine ⟨N,d,hB.trans_le hn,hd,hn.trans (n_le m N d),hr,?_⟩
  have hw : 2^2 ≤ den m 2 := by unfold den num powerIndex;omega
  rw [difference,width,max_eq_left hw]
  exact hh.trans (Nat.pow_le_pow_left (n_le _ _ _) _)

end Steps.Spacing
