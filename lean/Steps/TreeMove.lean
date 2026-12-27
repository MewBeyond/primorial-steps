import Steps.TreeArithmetic

/-! The complete input for the consecutive-integer transfer. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting

theorem tree_move {k r l : ℕ} (hr : 2 ≤ r) (hl : 0 < l) (hk : 3 ≤ k) (he : k = r*l) :
    ∃ F : ℤ[X], F.natDegree = (r-1)*(k-1) ∧ Reduced F ∧ ∃ M : ℕ, 0 < M ∧
      Move k (height r l k) (k*marked r l k) pair (absolute F)
        (fun _ => True) (fun t => t ≡ 0 [MOD M]) := by
  obtain ⟨Y,A,W,hy,hp,⟨z,hz⟩,ha,h₁,hw,h₂,h₃⟩ := family hr hl hk he
  obtain ⟨T,F,ht,ht',hf,hf',L,hL,h⟩ := rational_pair h₁ h₂ h₃
  obtain ⟨M,B,hm,hv⟩ := directed_values (a := 0) (m := 1) (c := 0) (z := z)
    (by decide) (hy.symm ▸ height_big hr l) hp (by simpa using hz)
  obtain ⟨C,_,hc⟩ := absolute_height T ht'
  refine ⟨F,hf.trans hw,hf',M,hm,B,C^k,L,hL,?_⟩
  filter_upwards [hv,hc,eventually_ge_atTop 1] with t hv' hc' ht'' hq
  obtain ⟨x,_,hx,he',hu⟩ := hv' hq
  have hx' : 0 < x := ht''.trans he'
  refine ⟨x,absolute T t,trivial,by unfold pair;positivity,he',by rwa [hy] at hu,?_,h _ _ hx⟩
  rw [mul_comm k,pow_mul,← mul_pow,← ha,← ht]
  exact Nat.pow_le_pow_left hc'.1 _

theorem pair_stream {k r l : ℕ} (n : ℕ) (hr : 2 ≤ r) (hl : 0 < l) (hk : 3 ≤ k)
    (he : k = r*l) :
    let z := Lifting.index k n ((r-1)*(k-1))
    Stream k (z.1+k*marked r l k*z.2) (z.2*height r l k) pair (fun _ => True) := by
  obtain ⟨F,hf,hg,M,hm,h⟩ := tree_move hr hl hk he
  have ht : 2 ≤ F.natDegree := by
    rw [hf]
    exact le_trans (by omega : 2 ≤ k-1) (Nat.le_mul_of_pos_left _ (by omega))
  have hp := height_big (k := k) hr l
  exact h.transfer (by omega) (by omega : 0 < height r l k)
    (by rw [mul_comm]) (iterated n 0 (by omega) hm ht hf.le hg)

end Steps.Tree
