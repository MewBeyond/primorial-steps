import Steps.FreshMarks

/-! Every order congruent to three modulo four, including seven. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

lemma rotated_cost {x u D T p e d S C A : ℕ} (hu : u^p ≤ C*D^e)
    (hx : x ≤ S*u^d) (ht : u^3*D ≤ A*T) :
    x^(p+3*e) ≤ S^(p+3*e)*(C*A^e)^d*T^(d*e) := by
  have hh : u^(p+3*e) ≤ C*A^e*T^e := by
    rw [pow_add,pow_mul]
    refine (Nat.mul_le_mul_right _ hu).trans ?_
    rw [mul_assoc,mul_comm (D^e),← mul_pow, mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
  refine (Nat.pow_le_pow_left hx _).trans ?_
  rw [mul_pow,pow_right_comm u,mul_assoc, pow_mul _ d e,pow_right_comm T,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)

lemma MarkedTriples.next {k n r p e : ℕ} (hn : n=2*r+1) (hk : k=2*n+1)
    (h : MarkedTriples k p e) : MarkedTriples k (p+3*e) ((3*n+1)*e) := by
  obtain ⟨C,hC,h⟩ := h
  have hs := size_pos n
  have ha := allowance_pos n
  refine ⟨size n^(p+3*e)*(C*(16*(allowance n)^3)^e)^(3*n+1),by positivity,
    fun M B hm _ => ?_⟩
  obtain ⟨u,v,D,hv,_,hc,hd,hu,hT,hq⟩ :=
    h (M*allowance n) ((B+2)*size n+4) (by positivity) (by omega)
  obtain ⟨x,y,T,hx,hy,hc',hd',hb,hr,hh,ht⟩ := rotate_triple hn hk hv hu hc hd hT
  exact ⟨x,y,T,hx,hy,hc',hd',hb,hr,rotated_cost hq hh ht⟩

theorem sequence {k n r : ℕ} (hn : n=2*r+1) (hk : k=2*n+1)
    (j : ℕ) : ∃ p : ℕ, (k-1)*p+2=2*(3*n+1)^j ∧ MarkedTriples k p ((3*n+1)^j) := by
  induction j with
  | zero => exact ⟨0,by simp,initial _⟩
  | succ j ih =>
    obtain ⟨p,hp,hh⟩ := ih
    rw [_root_.pow_succ']
    refine ⟨_,?_,hh.next hn hk⟩
    rw [mul_add,add_right_comm, hp,show k-1=2*n by omega]
    ring

theorem exponents {m k n r : ℕ} (hm : 3 ≤ m) (hn : n=2*r+1) (hk : k=2*n+1) (j : ℕ) :
    GcdAt m k ((3*n+1)^j) (2*k^2) := by
  induction m,hm using Nat.le_induction with
  | base =>
    obtain ⟨p,hp,ht⟩ := sequence hn hk j
    obtain ⟨a,ha,hg⟩ := charge_index (by omega : 3 ≤ k) hp
    exact ⟨_,hg,ht.forget.gcd ha⟩
  | succ m hm ih => exact ih.next hm (by omega)

theorem odd_gcd {m k : ℕ} (hm : 3 ≤ m) (hk : k%4=3) :
    Approaches m k Nat.gcd (common m k) (finish (common m k) k) := by
  intro p q hp
  let n := 2*(k/4)+1
  let j := 2*k^2*q
  have hl : j < (3*n+1)^j := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by unfold n;omega) _)
  exact (exponents hm (rfl : n=2*(k/4)+1) (by unfold n;omega : k=2*n+1) j).approaches hp hl

end Steps.Spacing.Mark
