import Steps.ReverseMore

/-! A fixed start at two terms and the reverse exponent from three onward. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

theorem ReverseBuild.improves {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k)
    (h : ReverseBuild m k true) : Improves m k start (rev m k) (finish (rev m k) k) := by
  obtain ⟨D,hD,hd⟩ := h.estimate hm hk
  intro B hB
  obtain ⟨N,d,hn,hd',hl,hr,hh⟩ := hd (D*B) (by positivity)
  rw [bonus,if_pos rfl,mul_assoc] at hh
  exact ⟨N,d,hn,hd',(Nat.le_mul_of_pos_left _ hD).trans hl,hr,
    (Nat.le_of_mul_le_mul_left hh hD).trans (Nat.pow_le_pow_left (d_le (by omega) N d) _)⟩

theorem start_matched {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) (hc : Matched k) :
    Improves m k start (rev m k) (finish (rev m k) k) :=
  ((matched_seed hk hc).seed.more hm).improves hm (by omega)

theorem start_square {m : ℕ} (hm : 3 ≤ m) :
    Attains m 2 start (rev m 2) (finish (rev m 2) 2) := by
  obtain ⟨C,hC,h⟩ := (pell_seed.seed.more hm).estimate hm le_rfl
  refine ⟨C,hC,fun B hB => ?_⟩
  obtain ⟨N,d,hn,hd,hl,hr,hh⟩ := h B hB
  simp only [bonus,Bool.false_eq_true,if_false,one_mul] at hh
  exact ⟨N,d,hn,hd,hl,hr,hh.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (d_le (by omega) N d) _))⟩

theorem two_fixed {k : ℕ} (hk : 2 ≤ k) :
    Attains 2 k start (rev 2 k) (finish (rev 2 k) k) ∧
      Attains 2 k Nat.gcd (common 2 k) (finish (common 2 k) k) := by
  have hpair (B : ℕ) (hB : 0 < B) :
      ∃ d : ℕ, 0 < d ∧ B ≤ top 2 1 d ∧ Progression k 2 1 d := by
    let d := (B+1)^k-1
    have ht := Nat.le_self_pow (by omega : k ≠ 0) (B+1)
    have he : 1+d = (B+1)^k := by unfold d;omega
    refine ⟨d,by omega,(by omega : B ≤ d).trans (d_le le_rfl 1 d),?_⟩
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · simpa using (full_power (k := k) (by decide : 0 < 1))
    rw [one_mul,he]
    exact full_power (by omega)
  constructor
  · refine ⟨1,by decide,fun B hB => ?_⟩
    obtain ⟨d,hd,hl,hf⟩ := hpair B hB
    refine ⟨1,d,by decide,hd,hl,hf,?_⟩
    rw [start,one_pow,one_mul]
    exact Nat.pow_pos (hB.trans_le hl)
  refine ⟨1,by decide,fun B hB => ?_⟩
  obtain ⟨d,hd,hl,hf⟩ := hpair B hB
  refine ⟨1,d,by decide,hd,hl,hf,?_⟩
  rw [Nat.gcd_one_left,one_pow,one_mul]
  exact Nat.pow_pos (hB.trans_le hl)

end Steps.Spacing
