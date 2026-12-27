import Steps.ThreeLower

/-! Replace x, x+1 by the triple 2, x+1, 2x. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def bonus (s : Bool) (B : ℕ) := if s then B else 1

def CheapPair (k : ℕ) (s : Bool) : Prop :=
  ∀ B : ℕ, 0 < B → ∃ x T : ℕ, B ≤ x ∧ 0 < T ∧
    Full k (T^k*x) ∧ Full k (T^k*(x+1)) ∧ bonus s B*T^(k-1) ≤ x^(k-2)

lemma matched_seed {k : ℕ} (hk : 3 ≤ k) (h : Matched k) : CheapPair k true := by
  intro B hB
  obtain ⟨x,T,hx,ht,hf,hu⟩ := (large_pair hk h).toBuild (by omega) B hB
  exact ⟨x,T,hx,ht,by simpa using hf 0 (by decide),by simpa using hf 1 (by decide),
    by simpa [bonus,powerIndex] using hu⟩

lemma pell_seed : CheapPair 2 false := by
  intro B hB
  let u := (unitPower 8 3 1 B).1
  let v := (unitPower 8 3 1 B).2
  have hh : u^2=1+8*v^2 := unitPower_norm (by decide) _
  have hu : 1 ≤ u := (unitPower_size (D := 8) (v := 1) (by decide : 0 < 3) B).1
  have hv : B ≤ v := by simpa using (unitPower_size (D := 8) (v := 1)
    (by decide : 0 < 3) B).2
  have hp : 0 < v := hB.trans_le hv
  refine ⟨8*v^2,1,by nlinarith,by decide,?_,?_,by simp [bonus]⟩
  · rw [one_pow,one_mul]
    exact full_mul (full_pow_more (by decide : 0 < 2) (by decide : 2 ≤ 3)) (full_power hp)
  rw [one_pow,one_mul,add_comm _ 1,← hh]
  exact full_power hu

def ReverseBuild (m k : ℕ) (s : Bool) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∃ b T : ℕ, B ≤ b ∧ 0 < T ∧
    (∀ i < m, Full k (T^k*(2+i*b))) ∧
    bonus s B*T^(k-1) ≤ C*b^powerIndex (m-1) k

lemma bonus_mono {A B : ℕ} (s : Bool) (h : A ≤ B) : bonus s A ≤ bonus s B := by
  cases s <;> simp [bonus,h]

lemma CheapPair.seed {k : ℕ} {s : Bool} (h : CheapPair k s) : ReverseBuild 3 k s := by
  refine ⟨2^(k-1)*2^(k-2),by positivity,fun B hB => ?_⟩
  obtain ⟨x,T,hx,ht,hf,hu,hv⟩ := h (B+1) (by omega)
  let b := x-1
  have hb : B ≤ b := by unfold b;omega
  have he : 2+b=x+1 := by unfold b;omega
  refine ⟨b,2*T,hb,by positivity,?_,?_⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rw [zero_mul,add_zero,mul_pow,mul_right_comm,← pow_succ]
      exact full_mul (full_pow_more (by decide) (by omega)) (full_power ht)
    · rw [one_mul,he,mul_pow,mul_assoc]
      exact full_mul (full_power (by decide)) hu
    rw [show 2+2*b=2*x by omega,mul_pow,mul_mul_mul_comm,← pow_succ]
    exact full_mul (full_pow_more (by decide) (by omega)) hf
  rw [show powerIndex (3-1) k = k-2 by simp [powerIndex],mul_pow,mul_left_comm,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  rw [← mul_pow]
  exact (Nat.mul_le_mul_right _ (bonus_mono s (by omega : B ≤ B+1))).trans
    (hv.trans (Nat.pow_le_pow_left (by omega) _))

end Steps.Spacing
