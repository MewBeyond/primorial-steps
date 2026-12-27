import Steps.Residues

/-! An extra index bucket suffices to separate roots above m/N with the same cofactor. -/

namespace Steps.Box

open Finset
open scoped Classical BigOperators

noncomputable section

variable {m N a b i j x y t : ℕ}

lemma bucket_lt {u v w : ℕ} (hw : 0 < w) (he : u/w = v/w) : v < u+w := by
  have hv : v < (v/w+1)*w := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
  rw [← he,add_mul,one_mul] at hv
  exact hv.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

lemma label_gap (hb : 0 < b) (hc : a.Coprime b) (ht : 0 < t)
    (hix : a+i*b = t*x^2) (hjy : a+j*b = t*y^2)
    (hx : m < x*N) (he : key a b t x = key a b t y) (hxy : x < y) :
    i*N+m ≤ j*N := by
  have hs := key_space hb hc hix hjy he hxy
  have hw : m*b ≤ (j*b-i*b)*N := by
    calc
      _ ≤ m*(2*(y-x)) := Nat.mul_le_mul_left _ hs
      _ = (m*2)*(y-x) := (mul_assoc _ _ _).symm
      _ ≤ ((y+x)*N)*(y-x) := Nat.mul_le_mul_right _ (by
        rw [add_mul]
        have := Nat.mul_le_mul_right N hxy.le
        omega)
      _ = (y^2-x^2)*N := by rw [Nat.sq_sub_sq]; ring
      _ ≤ t*(y^2-x^2)*N := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ ht)
      _ = _ := by rw [Nat.mul_sub_left_distrib,← hix,← hjy,Nat.add_sub_add_left]
  rw [Nat.sub_mul,mul_right_comm j,mul_right_comm i,← Nat.sub_mul] at hw
  have ho : i ≤ j := by
    have hv := Nat.mul_le_mul_left t (Nat.pow_le_pow_left hxy.le 2)
    rw [← hix,← hjy] at hv
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hv) hb
  have := Nat.le_of_mul_le_mul_right hw hb
  have := Nat.mul_le_mul_right N ho
  omega

lemma unique_label (hm : 0 < m) (hb : 0 < b) (hc : a.Coprime b) (ht : 0 < t)
    (hix : a+i*b = t*x^2) (hjy : a+j*b = t*y^2)
    (hx : m < x*N) (hy : m < y*N) (he : key a b t x = key a b t y)
    (hg : i*N/m = j*N/m) : i = j := by
  rcases lt_trichotomy x y with h|h|h
  · exact ((bucket_lt hm hg).not_ge (label_gap hb hc ht hix hjy hx he h)).elim
  · rw [h,← hjy] at hix
    exact Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel hix)
  · exact ((bucket_lt hm hg.symm).not_ge (label_gap hb hc ht hjy hix hy he.symm h)).elim


end

end Steps.Box
