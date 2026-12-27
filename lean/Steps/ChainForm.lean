import Steps.RationalLeaf

/-! The two-level polynomial chain, with the small separable factor retained. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting

def branch (r k : ℕ) := r*(k-1)+1

def height (r l k : ℕ) := r*branch r k*(1+k*(l-1))

def marked (r l k : ℕ) := branch r k + r + r*branch r k*(l-1)

noncomputable def second (G R : ℚ[X]) (r : ℕ) := R.comp (1-G^r)

noncomputable def chain (G R : ℚ[X]) (r k : ℕ) :=
  (G^r-1)*(second G R r)^k

noncomputable def block (G R : ℚ[X]) (r : ℕ) :=
  G*(X^r-1)*second G R r

lemma second_power {G R : ℚ[X]} {k r l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (he : k = r*l) (h : Kernel k (l-1) R) : G^k ∣ chain G R r k+1 := by
  have hv := outer hk h
  rw [Nat.sub_add_cancel hl] at hv
  obtain ⟨D,hd⟩ := hv
  have hi := congrArg (fun P : ℚ[X] => P.comp (1-G^r)) hd
  simp only [sub_comp,mul_comp,X_comp,one_comp,pow_comp] at hi
  rw [show 1-G^r-1 = -(G^r) by ring,neg_pow,← pow_mul,← he] at hi
  unfold chain second
  refine ⟨-((-1)^l*D.comp (1-G^r)),?_⟩
  linear_combination -hi

lemma block_power {G R W : ℚ[X]} {k r l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (he : k = r*l) (h : Kernel k (l-1) R) (hw : (X^r-1)^k*W ∣ G^r-1) :
    (block G R r)^k*W ∣ chain G R r k*(chain G R r k+1) := by
  obtain ⟨U,hu⟩ := hw
  obtain ⟨V,hv⟩ := second_power (G := G) hk hl he h
  refine ⟨U*V,?_⟩
  rw [hv,chain,hu,block,mul_pow,mul_pow]
  ring

lemma chain_base {G R : ℚ[X]} {k r l : ℕ} (hr : 0 < r) (h : Kernel k (l-1) R)
    (hg : G.eval 0 = 0) : (chain G R r k).eval 0 = -1 := by
  simp [chain,second,eval_comp,hg,zero_pow hr.ne',h.2.1]

end Steps.Tree
