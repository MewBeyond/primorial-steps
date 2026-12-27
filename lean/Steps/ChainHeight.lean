import Steps.ChainForm

/-! Both polynomial degrees and the defect of one. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting

lemma chain_height {G R : ℚ[X]} {k r l : ℕ} (hr : 0 < r)
    (h : Kernel k (l-1) R) (hn : G.natDegree = branch r k) (hg : G.eval 0 = 0) :
    (chain G R r k).natDegree = height r l k ∧
    (block G R r).natDegree = marked r l k := by
  have h₀ : 0 < branch r k := Nat.succ_pos _
  have hv : G ≠ 0 := by intro he;rw [he,natDegree_zero] at hn;omega
  have hi : (G^r-1).natDegree = r*branch r k := by rw [degree_minus,natDegree_pow,hn]
  have hu : G^r-1 ≠ 0 := by intro he;rw [he,natDegree_zero] at hi;exact (Nat.mul_pos hr h₀).ne hi
  have hl : (second G R r).natDegree = (l-1)*(r*branch r k) := by
    rw [second,natDegree_comp,h.1,← neg_sub (G^r) 1,natDegree_neg,hi]
  have hp : second G R r ≠ 0 := by
    intro he
    have ht := congrArg (fun Z : ℚ[X] => Z.eval 0) he
    simp [second,eval_comp,hg,zero_pow hr.ne',h.2.1] at ht
  have hj : ((X:ℚ[X])^r-1).natDegree = r := by rw [degree_minus,natDegree_X_pow]
  have hz : (X:ℚ[X])^r-1 ≠ 0 := by intro he;rw [he,natDegree_zero] at hj;omega
  constructor
  · rw [chain,natDegree_mul hu (pow_ne_zero _ hp),hi,natDegree_pow,hl,height];ring
  rw [block,natDegree_mul (mul_ne_zero hv hz) hp,natDegree_mul hv hz,hn,hj,hl,marked]
  ring

lemma defect {r l k : ℕ} (hl : 0 < l) (hk : 0 < k) (he : k = r*l) :
    (k-1)*marked r l k+1 = height r l k := by
  let n := k-1
  let t := l-1
  have h₀ : n+1 = k := by unfold n;omega
  have h₁ : t+1 = l := by unfold t;omega
  have hv : n+1 = r*(t+1) := by rw [h₀,h₁,he]
  unfold marked height branch
  change n*(r*n+1+r+r*(r*n+1)*t)+1 = r*(r*n+1)*(1+k*t)
  rw [← h₀]
  linear_combination (r*n+1)*hv

end Steps.Tree
