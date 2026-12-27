import Steps.BoxScale

/-! Selecting B and the lcm cut under the new height ceiling. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {H m N : ℕ}

set_option exponentiation.threshold 1024

lemma raised_envelope (hn : Nat.factorial 10 ≤ N) (hm : N^500 ≤ m)
    (hh : N^500*H^2 ≤ m^7) :
    ∃ B : ℕ, Scale m N B ∧ N^5*H ≤ m^3*B^2 := by
  let d := N^5*H/m^3
  let B := d.sqrt+1
  have hn' : 4 ≤ N := le_trans (by decide) hn
  have hm' := (Nat.pow_pos (by omega : 0 < N)).trans_le hm
  have he : N^5*H ≤ m^3*B^2 := by
    rw [mul_comm (m^3)]
    refine ((Nat.div_lt_iff_lt_mul (Nat.pow_pos hm' : 0 < m^3)).mp ?_).le
    rw [pow_two]
    exact Nat.lt_succ_sqrt d
  refine ⟨B,⟨hn,Nat.succ_pos _,hm,?_⟩,he⟩
  by_cases hz : d = 0
  · have hB : B = 1 := by simp [B,hz]
    rw [hB,one_pow,mul_one]
    exact (Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 50 ≤ 500)).trans
      hm
  have hd : 1 ≤ d.sqrt := Nat.le_sqrt.mpr (by simpa using (Nat.pos_of_ne_zero hz : 1 ≤ d))
  have hb : B^2*m^3 ≤ N^6*H := by
    calc
      _ ≤ (2*d.sqrt)^2*m^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by unfold B;omega) _)
      _ = 4*((d.sqrt*d.sqrt)*m^3) := by ring
      _ ≤ N*(N^5*H) := Nat.mul_le_mul hn' ((Nat.mul_le_mul_right _ (Nat.sqrt_le d)).trans
        (Nat.div_mul_le_self _ _))
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hm' : 0 < m^6)
  calc
    _ = N^50*(B^2*m^3)^2 := by ring
    _ ≤ N^50*(N^6*H)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = N^62*H^2 := by ring
    _ ≤ N^500*H^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < N) (by decide))
    _ ≤ m^7 := hh
    _ = _ := by ring

lemma raised_top (hm : 0 < m) (hn : 0 < N) (hh : N^500*H^2 ≤ m^7) :
    H ≤ m^4 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul]
  exact ((Nat.le_mul_of_pos_left _ (Nat.pow_pos hn)).trans hh).trans
    (Nat.pow_le_pow_right hm (by decide))

lemma raised_cut (hn : 2 ≤ N) (hm : N ≤ m) (hh : N^500*H^2 ≤ m^7) :
    H ≤ (m/N)^4 := by
  have hp : 0 < N := by omega
  have hr := Nat.div_pos hm hp
  have ht : m ≤ m/N*N^2 := by
    have h := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (m/N))
    rw [sq,← mul_assoc]
    exact h.le.trans (Nat.mul_le_mul_right _ (by nlinarith))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hp : 0 < N^8)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = N^16*H^2 := by ring
    _ ≤ N^500*H^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))
    _ ≤ m^7 := hh
    _ ≤ m^8 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ (m/N*N^2)^8 := Nat.pow_le_pow_left ht _
    _ = _ := by ring


end

end Steps.Box
