import Steps.Slice

/-! Explicit loss when the degree of the two columns is d and e=d*t. -/

namespace Steps.Pack

open Nat Finset
open scoped Classical

lemma bound_odd {A B F y K G L U V n d e : ℕ}
    (hk : 0 < K) (habc : Slice e K) (he' : 0 < e)
    (hA : 0 < A) (hB : 0 < B) (hf : 0 < F) (hy : 0 < y) (hl : 0 < L)
    (hg : A.gcd B ≤ G) (hs : A*B ∣ F^d)
    (he : A+y^n*V = B+y^n*U) (hu : U ≤ L) (hv : V ≤ L) :
    B^(e-1) ≤ (K*G*(rad F*(rad y*L)))^e := by
  rcases le_total A B with h|h
  · exact bound_larger hk habc he' hA hB hf hy hl hg hs he hv h
  rw [Nat.gcd_comm] at hg
  rw [mul_comm] at hs
  exact (Nat.pow_le_pow_left h _).trans
    (bound_larger hk habc he' hB hA hf hy hl hg hs he.symm hu h)

lemma clear_degrees {H d t n L : ℕ} (hh : 0 < H) (hd : 0 < d) (ht : 0 < t) (hn : n ≤ d)
    (he : (H^d)^(d*t-1) ≤ (L*H^(d-n))^(d*t)) :
    H^(n*t) ≤ L^t*H := by
  have hp : 0 < d*t := by positivity
  have hx := Nat.mul_le_mul_right (H^d) he
  rw [← pow_succ,show (d*t-1)+1=d*t by omega,mul_pow,mul_assoc] at hx
  apply (Nat.pow_le_pow_iff_left hd.ne').mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (H^(d-n))^(d*t) by positivity)
  calc
    _ = (H^n)^(d*t)*(H^(d-n))^(d*t) := by rw [← pow_mul H (n*t),← pow_mul H n, mul_right_comm n t d, mul_assoc]
    _ = (H^d)^(d*t) := by rw [← mul_pow,← pow_add,Nat.add_sub_of_le hn]
    _ ≤ _ := hx
    _ = _ := by rw [mul_pow (L^t),← pow_mul L,mul_comm t d];ring

lemma normalized {H d t n B M : ℕ} (hh : 0 < H) (hd : 0 < d) (ht : 0 < t)
    (hn : n ≤ d) (hp : 0 < n) (hb : H^d ≤ n^d*B)
    (he : B^(d*t-1) ≤ (M*H^(d-n))^(d*t)) :
    H^(n*t) ≤ (n^d*M)^t*H := by
  apply clear_degrees hh hd ht hn
  refine (Nat.pow_le_pow_left hb _).trans ?_
  rw [mul_assoc (n^d) M,mul_pow (n^d) B,mul_pow (n^d) (M*_)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)) he

end Steps.Pack
