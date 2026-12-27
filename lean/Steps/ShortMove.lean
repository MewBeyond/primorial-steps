import Steps.ShortFamily

/-! Use the integer class to transfer every fixed depth of the power divisor estimate. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing
open Steps.Coeffs
open UniqueFactorizationMonoid

theorem short_move {r l k c : ℕ} {s b D w a : ℤ} {f t u v : List ℤ} {R : ℚ[X]}
    (hr : 2 ≤ r) (hl : 0 < l) (hk : 3 ≤ k) (he : k = r*l)
    (h : Data r k s b D w a c f t u v) (hR : Kernel k (l-1) R) (hb : Clears b R) :
    let d := (r-1)*(k-1)
    let L := k*d-1
    ∃ F : ℤ[X], 2 ≤ F.natDegree ∧ F.natDegree ≤ d*L-k*d ∧ Reduced F ∧ ∃ M : ℕ, 0 < M ∧
      Move k (height r l k*L) (k*(marked r l k*L+d)) pair (absolute F)
        (fun _ => True) (fun t => t ≡ c [MOD M]) := by
  obtain ⟨Y,A,W,hy,hp,⟨z,hz⟩,ha,h₁,hw,hw',h₂,h₃⟩ := short_family hr hl hk he h hR hb
  obtain ⟨T,F,ht,ht',hf,hf',L,hL,hv'⟩ := rational_pair h₁ h₂ h₃
  have hY : 2 ≤ Y.natDegree := by
    rw [hy]
    have := (lower_orders hr hk).2
    exact (height_big hr l).trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨M,B,hm,hv⟩ := directed_values (a := 0) (m := 1) (c := c) (z := z)
    (by decide) hY hp (by simpa using hz)
  obtain ⟨C,_,hc⟩ := absolute_height T ht'
  refine ⟨F,hw.trans_eq hf.symm,hf.trans_le hw',hf',M,hm,B,C^k,L,hL,?_⟩
  filter_upwards [hv,hc,eventually_ge_atTop 1] with t hx' hc' ht'' hq
  obtain ⟨x,_,hx,he',hu⟩ := hx' hq
  have hx₀ : 0 < x := ht''.trans he'
  refine ⟨x,absolute T t,trivial,by unfold pair;positivity,he',by rwa [hy] at hu,?_,hv' _ _ hx⟩
  rw [mul_comm k,pow_mul,← mul_pow,← ha,← ht]
  exact Nat.pow_le_pow_left hc'.1 _

theorem short_stream (n : ℕ) {r l k c : ℕ} {s b D w a : ℤ} {f t u v : List ℤ} {R : ℚ[X]}
    (hr : 2 ≤ r) (hl : 0 < l) (hk : 3 ≤ k) (he : k = r*l)
    (h : Data r k s b D w a c f t u v) (hR : Kernel k (l-1) R) (hb : Clears b R) :
    let d := (r-1)*(k-1)
    let L := k*d-1
    let z := Lifting.index k n (d*L-k*d)
    Stream k (z.1+k*(marked r l k*L+d)*z.2) (z.2*(height r l k*L)) pair (fun _ => True) := by
  obtain ⟨F,hf,hf',hg,M,hm,hmv⟩ := short_move hr hl hk he h hR hb
  have hp := height_big (k := k) hr l
  have hv := (lower_orders hr hk).2
  exact hmv.transfer (by omega) (Nat.mul_pos (by omega) (by omega))
    (by rw [mul_comm]) (iterated n c (by omega) hm hf hf' hg)

end Steps.Tree
