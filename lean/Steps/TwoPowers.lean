import Steps.RootPair

/-! Clearing the real approximation, including a growing denominator. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma abs_choice {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ b ≤ e+f ∧
      (e=a ∧ e+f=b ∨ e=b ∧ e+f=a) ∧ (f:ℝ) = |(a:ℝ)-b| := by
  rcases lt_or_gt_of_ne h with he|he
  · refine ⟨a,b-a,ha,by omega,by omega,Or.inl ⟨rfl,by omega⟩,?_⟩
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr he.le)),Nat.cast_sub he.le]
  refine ⟨b,a-b,hb,by omega,by omega,Or.inr ⟨rfl,by omega⟩,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr he.le)),Nat.cast_sub he.le]

lemma nearby (k B : ℕ) (hk : 2 ≤ k) (hB : 0 < B) :
    ∃ q e f : ℕ, B ≤ q ∧ 0 < e ∧ 0 < f ∧ q^k ≤ e+f ∧
      Full k (2^k*e) ∧ Full k (2^k*(e+f)) ∧ f ≤ k*3^(k-1)*q^(k-2) := by
  let n := k*(3*B)^(k-1)
  obtain ⟨p,q,hp,hq,hqn,hg⟩ := rounded_root hk (by unfold n;positivity : 0 < n)
  obtain ⟨e,f,he,hf,h₁,h₂,h₃⟩ := abs_choice (Nat.pow_pos (n := k) hp)
    (show 0 < 2*q^k by positivity) (root_separate hk hq)
  push_cast at h₃
  rw [← h₃] at hg
  have hr : f*(n+1) ≤ k*(3*q)^(k-1) := by exact_mod_cast hg
  have hl : B ≤ q := by
    by_contra! hc
    have hh : k*(3*q)^(k-1) ≤ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ hc.le) _)
    have := Nat.le_mul_of_pos_left (n+1) hf
    omega
  have hv : f ≤ k*3^(k-1)*q^(k-2) := by
    apply Nat.le_of_mul_le_mul_right _ hq
    refine (Nat.mul_le_mul_left f (show q ≤ n+1 by omega)).trans (hr.trans_eq ?_)
    rw [mul_pow,← mul_assoc,mul_assoc _ (q^_),← pow_succ,show k-2+1=k-1 by omega]
  have ht : Full k (2^k*p^k) := full_mul (full_power (by decide)) (full_power hp)
  have hu : Full k (2^k*(2*q^k)) := by
    rw [← mul_assoc,← pow_succ]
    exact full_mul (full_pow_more (by decide) (by omega)) (full_power hq)
  refine ⟨q,e,f,hl,he,hf,by omega,?_⟩
  rcases h₂ with ⟨h,h'⟩|⟨h,h'⟩
  · exact ⟨h.symm ▸ ht,by rw [h'];exact hu,hv⟩
  exact ⟨h.symm ▸ hu,by rw [h'];exact ht,hv⟩

end Steps.Spacing
