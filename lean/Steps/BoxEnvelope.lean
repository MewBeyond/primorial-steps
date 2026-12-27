import Steps.BoxScale

/-! Choose the auxiliary parameter by rounding up the square root of the normalized height. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

set_option exponentiation.threshold 1024

variable {m N H a b : ℕ}

lemma envelope (hn : Nat.factorial 10 ≤ N) (hm : N^500 ≤ m)
    (hh : N^500*H^13 ≤ m^43) :
    ∃ B : ℕ, Scale m N B ∧ Margin m N B ∧ N^5*H ≤ m^3*B^2 := by
  let d := N^5*H/m^3
  let B := d.sqrt+1
  have hn' : 4 ≤ N := le_trans (by decide) hn
  have hm' := (Nat.pow_pos (by omega : 0 < N)).trans_le hm
  have he : N^5*H ≤ m^3*B^2 := by
    rw [mul_comm (m^3)]
    refine ((Nat.div_lt_iff_lt_mul (Nat.pow_pos hm' : 0 < m^3)).mp ?_).le
    rw [pow_two]
    exact Nat.lt_succ_sqrt d
  suffices h : Margin m N B from ⟨B,h.scale hn (Nat.succ_pos _) hm,h,he⟩
  unfold Margin
  by_cases hz : d = 0
  · have hB : B = 1 := by simp [B,hz]
    rw [hB,one_pow,mul_one]
    exact (Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 100 ≤ 500)).trans
      (hm.trans (Nat.le_self_pow (by decide) _))
  have hd : 1 ≤ d.sqrt := Nat.le_sqrt.mpr (by simpa using (Nat.pos_of_ne_zero hz : 1 ≤ d))
  have hb : B^2*m^3 ≤ N^6*H := by
    calc
      _ ≤ (2*d.sqrt)^2*m^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by unfold B;omega) _)
      _ = 4*((d.sqrt*d.sqrt)*m^3) := by ring
      _ ≤ N*(N^5*H) := Nat.mul_le_mul hn' ((Nat.mul_le_mul_right _ (Nat.sqrt_le d)).trans
        (Nat.div_mul_le_self _ _))
      _ = _ := by ring
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hm' : 0 < m^39)
  calc
    _ = N^200*(B^2*m^3)^13 := by ring
    _ ≤ N^200*(N^6*H)^13 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = N^278*H^13 := by ring
    _ ≤ N^500*H^13 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < N) (by decide))
    _ ≤ m^43 := hh
    _ = _ := by ring


end

end Steps.Box
