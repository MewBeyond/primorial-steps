import Steps.ChainHeight

/-! Both orientations yield a positive pair on an integer progression. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting

lemma orient {Y : ℚ[X]} (h : 2 ≤ Y.natDegree) (hv : Y.eval 0 = -1) :
    ∃ Z : ℚ[X], Z.natDegree = Y.natDegree ∧ 0 < Z.leadingCoeff ∧
      Z*(Z+1) = Y*(Y+1) ∧ ∃ z : ℤ, Z.eval 0 = z := by
  have hn := leadingCoeff_ne_zero.mpr (show Y ≠ 0 by
    intro he;rw [he,natDegree_zero] at h;omega)
  rcases lt_or_gt_of_ne hn with hl|hl
  · refine ⟨-Y-1,by rw [degree_minus,natDegree_neg],?_,by ring,0,by simp [hv]⟩
    have hd : (1:ℚ[X]).natDegree < (-Y).natDegree := by rw [natDegree_one,natDegree_neg];omega
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hd),leadingCoeff_neg]
    exact neg_pos.mpr hl
  exact ⟨Y,rfl,hl,rfl,-1,by simp [hv]⟩

lemma height_big {k r : ℕ} (hr : 2 ≤ r) (l : ℕ) : 2 ≤ height r l k := by
  exact hr.trans ((Nat.le_mul_of_pos_right r (show 0 < branch r k from Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.add_pos_left (by decide) _)))

theorem family {k r l : ℕ} (hr : 2 ≤ r) (hl : 0 < l) (hk : 3 ≤ k) (he : k = r*l) :
    ∃ Y A W : ℚ[X], Y.natDegree = height r l k ∧ 0 < Y.leadingCoeff ∧
      (∃ z : ℤ, Y.eval 0 = z) ∧ A.natDegree = marked r l k ∧ A ≠ 0 ∧
      W.natDegree = (r-1)*(k-1) ∧ W.Separable ∧ A^k*W ∣ Y*(Y+1) := by
  have hr' := show 0 < r by omega
  have hk' := show 0 < k by omega
  obtain ⟨S,hs⟩ := kernel hr' (k-1)
  obtain ⟨R,h⟩ := kernel hk' (l-1)
  obtain ⟨W,hw,h₁,h₂⟩ := rational_leaf hr' hk' hs
  obtain ⟨hg,_,hn,_⟩ := inner_facts hr' hs
  obtain ⟨hc,hb⟩ := chain_height hr' h hn hg
  obtain ⟨Y,hy,hy',hY,h₀⟩ := orient ((height_big hr l).trans_eq hc.symm) (chain_base hr' h hg)
  refine ⟨Y,block (inner r S) R r,W,hy.trans hc,hy',h₀,hb,?_,hw,h₁,?_⟩
  · intro hv
    rw [hv,natDegree_zero,marked,branch] at hb
    omega
  rw [hY]
  exact block_power hk' hl he h h₂

end Steps.Tree
