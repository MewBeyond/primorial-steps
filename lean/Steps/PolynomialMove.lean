import Steps.MoveIdentity

/-! One complete lift, with a strictly bounded degree for the residual problem. -/

namespace Steps.Lifting

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors

lemma residual_order {d k m : ℕ} (_hd : 2 ≤ d) (hm : d ≤ m) :
    d*(k*d)-k*d ≤ k*m*(m-1) := by
  have he : d*(k*d)-k*d = k*d*(d-1) := by
    rw [Nat.mul_sub, mul_one, mul_comm d]
  rw [he]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left k hm) (by omega)

theorem polynomial_move {F : ℤ[X]} {k m d : ℕ} (a : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (hd : 2 ≤ F.natDegree) (hb : F.natDegree ≤ d) (hf : Reduced F) :
    ∃ W : ℤ[X], 2 ≤ W.natDegree ∧ W.natDegree ≤ k*d*(d-1) ∧ Reduced W ∧
      ∃ c M : ℕ, 0 < M ∧ Move k (k*F.natDegree) (k*F.natDegree)
        (absolute F) (absolute W) (fun x => x ≡ a [MOD m]) (fun t => t ≡ c [MOD M]) := by
  have hv : F ≠ 0 := fun e => by rw [e,natDegree_zero] at hd;omega
  have he := degree_overQ F
  obtain ⟨s,hs⟩ := sign_stable _ hv
  obtain ⟨c,hc⟩ := hs.exists
  have hc' : (overQ F).eval (c:ℚ) ≠ 0 := by
    rw [ev]
    exact_mod_cast right_ne_zero_of_mul (by omega : s*F.eval (c:ℤ) ≠ 0)
  have hs' : (overQ F).Separable := hf
  obtain ⟨Y,hy,hl,⟨G,hg⟩,z,hz⟩ := directed_lift a (by omega : 1 ≤ k) hm
    (by omega : 0 < (overQ F).natDegree) hs' hc'
  have hy' : 3 ≤ Y.natDegree := by rw [hy,he];nlinarith
  obtain ⟨h₁,h₂⟩ := residue_degree (by omega) hs' (by omega) hy' hg
  obtain ⟨W,hw,hw',h₃,D,hD,h₄⟩ := residual_model h₁
  obtain ⟨M,B,hM,ht⟩ := directed_values hm (by omega : 2 ≤ Y.natDegree) hl hz
  refine ⟨W,hw,?_,h₃,c,M,hM,?_⟩
  · rw [hw']
    rw [hy,he] at h₂
    exact h₂.trans (residual_order hd hb)
  have hh := to_move hv hD hg h₄ ht
  rwa [hy,he] at hh

end Steps.Lifting
