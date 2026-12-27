import Steps.ShortPoint

/-! Degrees after using the short representative in the Hermite congruence. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing
open Steps.Coeffs
open UniqueFactorizationMonoid

lemma lower_orders {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) :
    2 ≤ (r-1)*(k-1) ∧ 3 ≤ k*((r-1)*(k-1))-1 := by
  have hd := le_trans (by omega : 2 ≤ k-1) (Nat.le_mul_of_pos_left _ (by omega : 0 < r-1))
  exact ⟨hd,by have := Nat.mul_le_mul hk hd;omega⟩

theorem short_family {r l k c : ℕ} {s b D w a : ℤ} {f t u v : List ℤ} {R : ℚ[X]}
    (hr : 2 ≤ r) (hl : 0 < l) (hk : 3 ≤ k) (he : k = r*l)
    (h : Data r k s b D w a c f t u v) (hR : Kernel k (l-1) R) (hb : Clears b R) :
    let d := (r-1)*(k-1)
    let L := k*d-1
    ∃ Y A W : ℚ[X], Y.natDegree = height r l k*L ∧ 0 < Y.leadingCoeff ∧
      (∃ z : ℤ, Y.eval (c:ℚ) = z) ∧ A.natDegree = marked r l k*L+d ∧ A ≠ 0 ∧
      2 ≤ W.natDegree ∧ W.natDegree ≤ d*L-k*d ∧ W.Separable ∧ A^k*W ∣ Y*(Y+1) := by
  have hr' : 0 < r := by omega
  have hk' : 0 < k := by omega
  obtain ⟨hs,hD,hf,hu,hz,hd,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨S,hS⟩ := kernel hr' (k-1)
  have hg := leaf_identity hr' hk' hS hz hd
  obtain ⟨hsf,hw⟩ := use_branch hr' hk' hS hs hg
  have hp := block_power hk' hl he hR hw
  obtain ⟨hg₀,_,hn,_⟩ := inner_facts hr' hS
  obtain ⟨hc,ha⟩ := chain_height hr' hR hn hg₀
  obtain ⟨hx,hd'⟩ := Coeffs.conversion hD h₁ h₂
  obtain ⟨hf₀,hf'⟩ := Coeffs.degree hf
  have hu' := Coeffs.degrees hD hu
  obtain ⟨hm,hn'⟩ := lower_orders hr hk
  obtain ⟨W,hW,hW₁,hW₂,hW₃⟩ := pull_power hk' hf₀ hsf hx hd' (hf'.symm ▸ hm)
    (hu'.symm ▸ hn') hp
  rw [hf',hu'] at hW₂
  obtain ⟨x,z,hx',hz'⟩ := Coeffs.witness hD h₃ h₄
  obtain ⟨w',hw'⟩ := marked_input hs hg hz'
  obtain ⟨y,hy⟩ := chain_point r hb hw'
  let B := (block (inner r S) R r).comp (lift u D)
  have hB : B.natDegree = marked r l k*(k*((r-1)*(k-1))-1) := by
    unfold B; rw [natDegree_comp,ha,hu']
  have hB₀ : B ≠ 0 := by
    intro e
    have hp' : 0 < marked r l k := by unfold marked branch;omega
    have hq : 0 < k*((r-1)*(k-1))-1 := by omega
    rw [e,natDegree_zero] at hB
    exact (Nat.mul_pos hp' hq).ne hB
  let Z := (chain (inner r S) R r k).comp (lift u D)
  have hZ : Z.natDegree = height r l k*(k*((r-1)*(k-1))-1) := by
    unfold Z; rw [natDegree_comp,hc,hu']
  have hZ' : 2 ≤ Z.natDegree := by
    rw [hZ]
    exact (height_big hr l).trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨Y,hY,hp',hprod,hc'⟩ := aim (c := c) (z := y) hZ' (by unfold Z; rw [eval_comp,hx',hy])
  refine ⟨Y,B*poly f,W,hY.trans hZ,hp',hc',?_,mul_ne_zero hB₀ hf₀,hW₁,hW₂,hW,?_⟩
  · rw [natDegree_mul hB₀ hf₀,hB,hf']
  rw [hprod]
  exact hW₃

end Steps.Tree
