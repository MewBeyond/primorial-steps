import Steps.TwoSpacing

/-! Add a term at the price of the kth power of its reduced value. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma next_reduced {N d m k : ℕ} (hm : 2 ≤ m) (hn : 0 < N)
    (h : Progression k m N d) :
    ∃ z : ℕ, 0 < z ∧ z*N.gcd d ≤ 2*top m N d ∧
      z^k*top m N d ≤ top (m+1) (z^k*N) (z^k*d) ∧
      Progression k (m+1) (z^k*N) (z^k*d) := by
  let g := N.gcd d
  let a := N/g
  let b := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have he : g*a=N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
  have hf : g*b=d := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
  have ha : 0 < a := Nat.pos_of_mul_pos_left (by omega : 0 < g*a)
  have hc := ((shape_iff hm ha (Nat.coprime_div_gcd_div_gcd hg) hg).mp
    (by rwa [he,hf] : Progression k m (g*a) (g*b))).1
  let z := a+m*b
  have hz : 0 < z := by unfold z;omega
  have hu : z*N.gcd d=top m N d+d := by
    change (a+m*b)*g=N+(m-1)*d+d
    rw [mul_comm, mul_add, he, mul_left_comm, hf,add_assoc,← succ_mul,
      show (m-1).succ=m by omega]
  refine ⟨z,hz,by have := d_le hm N d; omega,?_,?_⟩
  · unfold top
    rw [mul_add,mul_left_comm (z^k) (m-1)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  intro i hi
  rw [mul_left_comm i,← mul_add]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
  · rw [show N+i*d = g*z by unfold z;rw [mul_add,he,mul_left_comm,hf],
        mul_left_comm,← pow_succ]
    exact full_mul hc (full_pow_more hz (by omega))
  exact full_mul (full_power hz) (h i hl)

lemma next_height {k z g X a e C : ℕ} (hh : g^(a+e) ≤ C*X^a)
    (hz : z*g ≤ 2*X) :
    (z^k*g)^(a+k*e+e) ≤ C*2^(k*e)*(z^k*X)^(a+k*e) := by
  have hu := Nat.mul_le_mul hh (Nat.pow_le_pow_left hz (k*e))
  rw [mul_pow z,mul_pow 2] at hu
  rw [mul_pow,pow_add (z^k),← pow_mul z k e,mul_pow (z^k) X]
  refine le_trans ?_ (le_trans (Nat.mul_le_mul_left ((z^k)^(a+k*e)) hu) ?_)
  · rw [show a+k*e+e=a+e+k*e by omega,pow_add g]
    exact le_of_eq (by ring)
  rw [pow_add X]
  exact le_of_eq (by ring)

theorem add_gcd_term {k m a e : ℕ} (hm : 2 ≤ m)
    (h : Attains m k Nat.gcd a (a+e)) :
    Attains (m+1) k Nat.gcd (a+k*e) (a+k*e+e) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C*2^(k*e),by positivity,fun B hB => ?_⟩
  obtain ⟨N,d,hn,hd,hx,hr,hh⟩ := h B hB
  obtain ⟨z,hz,ht,hl,hs⟩ := next_reduced hm hn hr
  refine ⟨_,_,by positivity,by positivity,hx.trans
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans hl),hs,?_⟩
  rw [Nat.gcd_mul_left]
  exact (next_height hh ht).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))

end Steps.Spacing
