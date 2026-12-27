import Steps.LargePair

/-! For even k we retain the entire k/2 from the geometric sum at
    every step, including the odd part. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma geometric_charge (m j : ℕ) :
    ∃ r : ℕ, (1+m)^j = 1+m*(j+m*r) := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨r+j+m*r,by rw [pow_succ,hr];ring⟩

lemma factor_gain {k x v u : ℕ} (he : Even k) (hd : k ∣ x)
    (hx : u^k = 1+x) (hv : v = 1+2*x) :
    2*k*u^k*x ∣ v^k-1 := by
  obtain ⟨j,hj⟩ := he
  let m := 4*u^k*x
  have hh : v^2 = 1+m := by unfold m;rw [hv,hx];ring
  have ht : v^k = (1+m)^j := by rw [← hh,← pow_mul,two_mul,← hj]
  obtain ⟨r,hr⟩ := geometric_charge m j
  have hd' : j ∣ m := dvd_mul_of_dvd_right
    ((show j ∣ k by exact ⟨2,by omega⟩).trans hd) _
  rw [ht,hr,Nat.add_sub_cancel_left,show 2*k*u^k*x = m*j by unfold m;rw [hj];ring]
  exact Nat.mul_dvd_mul_left _ (dvd_add (dvd_refl j) (dvd_mul_of_dvd_left hd' _))

lemma tower_height {u v k : ℕ} (hk : 4 ≤ k) (hv : v ≤ 2*u^k) :
    2*v ≤ (2*u)^k := by
  calc
    _ ≤ 2*(2*u^k) := Nat.mul_le_mul_left _ hv
    _ = 2^2*u^k := by ring
    _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_right _
                   (Nat.pow_le_pow_right (by decide) (by omega))

theorem iteration {k : ℕ} (hk : 4 ≤ k) (he : Even k) (n : ℕ) :
    ∃ u W x : ℕ, n+k ≤ x ∧ 0 < W ∧ u^k = 1+x ∧ k ∣ x ∧
      (2*k)^n*W^k ∣ x ∧ u ≤ (k+1)*2^n*W^(k-1) ∧ 2*u ≤ (2*(k+1))^(k^n) := by
  induction n with
  | zero =>
    have hv : k+1 ≤ (k+1)^k := (pow_one _).ge.trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have ht := geom_sum_mul_add k k
    refine ⟨k+1,1,(k+1)^k-1,by omega,by decide,by omega,?_,by simp,by simp,by simp⟩
    rw [← ht,Nat.add_sub_cancel]
    exact dvd_mul_left _ _
  | succ n ih =>
    obtain ⟨u,W,x,hl,hw,hx,hd,hs,hu,hh⟩ := ih
    let v := 1+2*x
    have hp : 0 < u := Nat.pos_of_ne_zero fun h => by
      rw [h,zero_pow (by omega : k ≠ 0)] at hx;omega
    have hv : v ≤ v^k := (pow_one v).ge.trans (Nat.pow_le_pow_right
      (by unfold v;omega) (by omega))
    have ht : v ≤ 2*u^k := by unfold v;omega
    have hg : 2*k*u^k*x ∣ v^k-1 := factor_gain he hd hx rfl
    refine ⟨v,W*u,v^k-1,by unfold v at *;omega,by positivity,
      by unfold v at *;omega,?_,?_,?_,?_⟩
    · exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) hg
    · rw [pow_succ,mul_pow W,show (2*k)^n*(2*k)*(W^k*u^k) =
        2*k*u^k*((2*k)^n*W^k) by ring]
      exact dvd_trans (Nat.mul_dvd_mul_left _ hs) hg
    · calc
        _ ≤ 2*u^k := ht
        _ = 2*(u*u^(k-1)) := by rw [← _root_.pow_succ',show (k-1)+1 = k by omega]
        _ ≤ 2*((k+1)*2^n*W^(k-1)*u^(k-1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)
        _ = _ := by rw [mul_pow W,pow_succ];ring
    rw [pow_succ k,pow_mul]
    exact (tower_height hk ht).trans (Nat.pow_le_pow_left hh _)

end Steps.Spacing
