import Steps.Indices

/-! Three consequences of the single inequality, with the numerator
    truncated to zero in the vacuous ranges. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma project_d {m k : ℕ} : Restriction m k difference (num m k) (width m k) := by
  intro N d _ hd
  let g := N.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hr := rad_pos (d/g)
  have hx : g*rad (d/g) ≤ d := gcd_reduced hd
  refine ⟨k,rfl,?_⟩
  rw [mul_assoc]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left (n_le _ _ _) _) ?_
  apply le_trans _ (Nat.pow_le_pow_left hx (width m k))
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hg (le_max_left _ _))
    (Nat.pow_le_pow_right hr (le_max_right _ _))

lemma cross_bound {m k N d : ℕ} (hm : 2 ≤ m) (hd : 0 < d) (hv : k^2 ≤ den m k) :
    (N.gcd d)^(den m k) * (rad (d/(N.gcd d)))^(k^2) ≤
      (top m N d)^(k^2)*(N.gcd d)^(den m k-k^2) := by
  have hx := (gcd_reduced (N := N) hd).trans (d_le hm N d)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx (k^2)))
  rw [mul_pow,mul_right_comm ((N.gcd d)^(k^2)),← pow_add,Nat.add_sub_of_le hv]

lemma project_n {m k : ℕ} (hm : 2 ≤ m) (h : 0 < rev m k) :
    Restriction m k start (rev m k) (finish (rev m k) k) := by
  intro N d hn hd
  unfold rev at h
  have hv : k^2 ≤ den m k := by unfold den;omega
  have he : finish (rev m k) k = k+(den m k-k^2) := by unfold finish rev den;omega
  refine ⟨k^2,by unfold rev;omega,?_⟩
  rw [start,he,pow_add N,mul_left_comm (top m N d ^ _) (N^k),mul_assoc]
  exact Nat.mul_le_mul_left _ ((cross_bound hm hd hv).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.gcd_le_left d hn) _)))

lemma project_g {m k : ℕ} (hm : 2 ≤ m) (h : 0 < common m k) :
    Restriction m k Nat.gcd (common m k) (finish (common m k) k) := by
  intro N d _ hd
  unfold common at h
  have hv : k^2 ≤ den m k := by unfold den;omega
  have he : finish (common m k) k = den m k-k^2 := by unfold finish common den;omega
  refine ⟨k+k^2,by unfold common;omega,?_⟩
  rw [he,pow_add (top m N d),mul_assoc,mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (n_le _ _ _) _) (cross_bound hm hd hv)

end Steps.Spacing
