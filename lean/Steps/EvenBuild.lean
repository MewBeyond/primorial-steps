import Steps.EvenTower

/-! Individual even-power divisors, with an explicit gain as a function
    of height, then the unconditional endpoint for spacing. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma gain_algebra {k j u x W : ℕ} (hk : 4 ≤ k) (hx : u^k = 1+x)
    (hu : u ≤ (k+1)*2^(j*k)*W^(k-1)) :
    (k^(k-1))^j*x ≤ 2^j*(k+1)*(((2*k)^j*W)*u)^(k-1) := by
  calc
    _ ≤ (k^(k-1))^j * u^k := Nat.mul_le_mul_left _ (by omega)
    _ = (k^(k-1))^j * (u*u^(k-1)) := by
      rw [← _root_.pow_succ',show (k-1)+1 = k by omega]
    _ ≤ (k^(k-1))^j * ((k+1)*2^(j*k)*W^(k-1)*u^(k-1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)
    _ = _ := by
      rw [pow_mul 2 j k,show (2^j)^k = 2^j*(2^j)^(k-1) by
        rw [← _root_.pow_succ',show (k-1)+1 = k by omega],pow_right_comm k (k-1) j]
      simp only [mul_pow]
      ring

theorem even_growth {k : ℕ} (hk : 4 ≤ k) (he : Even k) (j : ℕ) :
    ∃ x a b : ℕ, j*k+k ≤ x ∧ x+1 ≤ (2*(k+1))^(k^(j*k+1)) ∧
      a^k ∣ x ∧ b^k ∣ x+1 ∧
      (k^(k-1))^j*x ≤ 2^j*(k+1)*(a*b)^(k-1) := by
  obtain ⟨u,W,x,hl,_,hx,_,hd,hu,hh⟩ := iteration hk he (j*k)
  rw [pow_mul (2*k),← mul_pow] at hd
  refine ⟨x,(2*k)^j*W,u,hl,?_,hd,by rw [add_comm x,← hx],gain_algebra hk hx hu⟩
  rw [add_comm x,← hx,pow_succ k,pow_mul]
  exact Nat.pow_le_pow_left (by omega) k

theorem even_pair {k : ℕ} (hk : 4 ≤ k) (he : Even k) : LargePair k := by
  intro B _
  let j := (k+1)*B
  obtain ⟨x,a,b,hx,_,ha,hb,hg⟩ := even_growth hk he j
  have hj : B ≤ j := Nat.le_mul_of_pos_left B (by omega : 0 < k+1)
  have hv : j ≤ j*k := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨x,a,b,by omega,ha,hb,?_⟩
  have ht : 2^j*j ≤ (k^(k-1))^j := by
    calc
      _ ≤ (2:ℕ)^j*2^j := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 4^j := by rw [← mul_pow,show 2*2 = (4:ℕ) by decide]
      _ ≤ _ := Nat.pow_le_pow_left (hk.trans ((pow_one k).ge.trans
        (Nat.pow_le_pow_right (by omega) (by omega)))) _
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^j*(k+1))
  rw [← mul_assoc,mul_assoc (2^j) (k+1) B]
  exact (Nat.mul_le_mul_right _ ht).trans hg

theorem two_even {k : ℕ} (hk : 4 ≤ k) (he : Even k) : Build 2 k 1 :=
  (even_pair hk he).toBuild (by omega)

theorem fast_even {k m : ℕ} (hk : 4 ≤ k) (he : Even k) (hm : 2 ≤ m) : Fast m k :=
  ((two_even hk he).more le_rfl hm).fast (by omega) (by decide)

end Steps.Spacing
