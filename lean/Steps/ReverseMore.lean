import Steps.ReverseSeed

/-! Extension and rescaling with a moving difference. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma ReverseBuild.extend {m k : ℕ} {s : Bool} (hm : 3 ≤ m) (h : ReverseBuild m k s) :
    ReverseBuild (m+1) k s := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C*(2+m)^(k-1),by positivity,fun B hB => ?_⟩
  obtain ⟨b,T,hb,ht,hf,hu⟩ := h B hB
  let z := 2+m*b
  have hz : 0 < z := by unfold z;omega
  have hl : z ≤ (2+m)*b := by unfold z;rw [add_mul];omega
  refine ⟨b,T*z,hb,by positivity,?_,?_⟩
  · intro i hi
    rw [mul_pow]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
    · subst i
      change Full k (T^k*z^k*z)
      rw [mul_assoc,← pow_succ]
      exact full_mul (full_power ht) (full_pow_more hz (by omega))
    rw [mul_right_comm]
    exact full_mul (hf i he) (full_power hz)
  have he : powerIndex (m+1-1) k = powerIndex (m-1) k + (k-1) := by
    unfold powerIndex
    rw [show m+1-1-2=m-1-2+1 by omega,mul_add,mul_one]
    omega
  rw [he,pow_add,mul_pow T,← mul_assoc]
  refine (Nat.mul_le_mul hu (Nat.pow_le_pow_left hl _)).trans_eq ?_
  rw [mul_pow]
  ring

lemma ReverseBuild.more {m k : ℕ} {s : Bool} (hm : 3 ≤ m) (h : ReverseBuild 3 k s) :
    ReverseBuild m k s := by
  induction m,hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact ih.extend hm

lemma rev_eq {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) :
    rev m k = k*powerIndex (m-1) k := by
  have hi : powerIndex m k = powerIndex (m-1) k + (k-1) := by
    unfold powerIndex
    rw [show m-2=m-1-2+1 by omega,mul_add,mul_one];omega
  rw [rev,num,hi,mul_add,add_assoc,show k*(k-1)+k=k^2 by
    nlinarith [congrArg (fun z => k*z) (Nat.sub_add_cancel (by omega : 1 ≤ k))],Nat.add_sub_cancel]

lemma scale_gain {k b T B C p : ℕ} (hk : 1 ≤ k) (h : B*T^(k-1) ≤ C*b^p) :
    B*(T^k)^(finish (k*p) k) ≤ C^k*(T^k*b)^(k*p) := by
  have hg := Nat.pow_le_pow_left h k
  rw [mul_pow,mul_pow C,pow_right_comm T (k-1) k,← pow_mul b,mul_comm p] at hg
  have ht := (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) B)).trans hg
  rw [finish,pow_add,mul_left_comm B,mul_pow (T^k),mul_left_comm (C^k)]
  exact Nat.mul_le_mul_left _ ht

lemma ReverseBuild.estimate {m k : ℕ} {s : Bool} (hm : 3 ≤ m) (hk : 2 ≤ k)
    (h : ReverseBuild m k s) :
    ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, 0 < B → ∃ N d : ℕ, 0 < N ∧ 0 < d ∧ B ≤ top m N d ∧
      Progression k m N d ∧ bonus s B*N^(finish (rev m k) k) ≤ D * d^(rev m k) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨2^(finish (rev m k) k)*C^k,by positivity,fun B hB => ?_⟩
  obtain ⟨b,T,hb,ht,hf,hu⟩ := h B hB
  have hp := hB.trans_le hb
  refine ⟨T^k*2,T^k*b,by positivity,by positivity,
    hb.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < T^k)).trans
      (d_le (by omega : 2 ≤ m) _ _)),?_,?_⟩
  · intro i hi
    rw [mul_left_comm i,← mul_add]
    exact hf i hi
  rw [rev_eq hm hk,mul_pow (T^k) 2,mul_assoc (_^_) (C^k),mul_comm ((T^k)^_) (2^_),
    mul_left_comm]
  exact Nat.mul_le_mul_left _ (scale_gain (by omega) hu)

end Steps.Spacing
