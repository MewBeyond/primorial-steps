import Steps.PayTriple

/-! The cost of the missing kth powers determines the exponent of the gcd. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma quotient_cost {u v D T k C p e j : ℕ} (hv : v < u)
    (he : u*v*(u-v)=D^k*T) (hh : u^p ≤ C*D^e) (hj : k*p+j=3*e) :
    T^e ≤ C^k*u^j := by
  have hl : D^k*T ≤ u^3 := by
    rw [← he,pow_succ,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hv.le) (Nat.sub_le u v)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < u) (n := k*p))
  calc
    _ = (u^p)^k*T^e := by rw [mul_comm k,pow_mul]
    _ ≤ (C*D^e)^k*T^e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
    _ = C^k*(D^k*T)^e := by rw [mul_pow,mul_pow,pow_right_comm D,mul_assoc]
    _ ≤ C^k*(u^3)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
    _ = _ := by rw [← pow_mul,← hj,pow_add,mul_left_comm]

lemma clear_height {k g X T u e j C : ℕ} (hg : g ≤ 2*(2*T)^k)
    (ht : T^e ≤ C^k*u^j) (hh : (2*T)^k*u ≤ X) :
    g^(k*j+e) ≤ 2^(k*j+e)*(2^e*C^k)^k*X^(k*j) := by
  have hs : ((2*T)^k)^e ≤ (2^e*C^k)^k*u^(k*j) := by
    rw [pow_right_comm,mul_pow]
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) k).trans_eq ?_
    rw [← mul_assoc,mul_pow (2^e*_ : ℕ),← pow_mul,mul_comm j]
  refine (Nat.pow_le_pow_left hg _).trans ?_
  rw [mul_pow,pow_add ((2*T)^k),mul_assoc (2^_)]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul_left _ hs).trans (le_trans ?_
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)))
  rw [mul_pow ((2*T)^k),mul_left_comm]

theorem ThreeMarks.gcd {h k p e j : ℕ} (hm : ThreeMarks h k p e) (hj : k*p+j=3*e) :
    Attains 3 k Nat.gcd (k*j) (k*j+e) := by
  obtain ⟨C,hC,h⟩ := hm
  refine ⟨2^(k*j+e)*(2^e*C^k)^k,by positivity,fun B _ => ?_⟩
  obtain ⟨u,v,D,hv,hu,hc,_,hl,⟨T,he⟩,hd⟩ := h (B+3) (by omega)
  have hu' := Nat.le_mul_of_pos_right (B+3) hv
  have hx : 0 < u := by omega
  have ht : 0 < T := Nat.pos_of_mul_pos_left (by
    rw [← he]
    exact Nat.mul_pos (Nat.mul_pos hx hv) (by omega) : 0 < D^k*T)
  obtain ⟨N,d,hn,hd',hh,hr,hg⟩ := mark_progression hv
    ((Nat.mul_le_mul_right v (by omega : 3 ≤ B+3)).trans hl) hc he
  exact ⟨N,d,hn,hd',(show B ≤ u by omega).trans
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans hh),hr,
      clear_height hg (quotient_cost hu he hd hj) hh⟩

end Steps.Spacing
