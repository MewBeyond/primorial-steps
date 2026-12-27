import Steps.StepUnits

/-! Lifting the quadratic leftover one base-23 digit at a time.
    On the norm-one curve we write the leftover as 1 + 330y² - 30xy. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma root_digit (M q : ℕ) :
    ∃ j : ℕ, j ≤ 22 ∧ M*q+16*(j*(19*M)) ≡ 0 [MOD 23*M] := by
  let j := 9*q%23
  refine ⟨j,Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)),?_⟩
  have h : q+304*j ≡ 0 [MOD 23] := by
    apply ((Nat.mod_modEq (9*q) 23).mul_left 304 |>.add_left q).trans
    exact Nat.modEq_zero_iff_dvd.mpr ⟨119*q,by ring⟩
  rw [show M*q+16*(j*(19*M)) = (q+304*j)*M by ring]
  simpa only [zero_mul] using h.mul_right' M

lemma shift_digit {x y M q t : ℕ} (hx : x ≡ 2 [MOD 23]) (hy : y ≡ 20 [MOD 23])
    (hg : 23 ∣ M) (ht : M ∣ t) (he : 1+330*y^2 = 30*x*y+M*q)
    (hc : M*q+16*t ≡ 0 [MOD 23*M]) :
    1+330*(y+x*t)^2 ≡ 30*(x+77*y*t)*(y+x*t) [MOD 23*M] := by
  have hh : 660*x*y ≡ 30*x^2+2310*y^2+16 [MOD 23] := by
    apply ((hx.mul_left 660).mul hy).trans
    apply Nat.ModEq.trans (by decide : 660*2*20 ≡ 30*2^2+2310*20^2+16 [MOD 23])
    exact ((((hx.pow 2).mul_left 30).add ((hy.pow 2).mul_left 2310)).add_right 16).symm
  have hr : t^2 ≡ 0 [MOD 23*M] := by
    rw [sq]
    exact Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul (hg.trans ht) ht)
  have hd : 660*x*y*t ≡ (30*x^2+2310*y^2+16)*t [MOD 23*M] := by
    rw [mul_comm (660*x*y),mul_comm (_+16),mul_comm 23 M]
    exact mod_scale ht hh
  calc
    _ = 1+330*y^2+660*x*y*t+330*x^2*t^2 := by ring
    _ ≡ (30*x*y+M*q)+(30*x^2+2310*y^2+16)*t+330*x^2*0 [MOD 23*M] := by
      rw [he]
      exact (hd.add_left _).add (hr.mul_left _)
    _ = 30*x*y+(30*x^2+2310*y^2)*t+(M*q+16*t)+2310*x*y*0 := by ring
    _ ≡ 30*x*y+(30*x^2+2310*y^2)*t+0+2310*x*y*t^2 [MOD 23*M] :=
      (hc.add_left _).add (hr.symm.mul_left _)
    _ = _ := by ring

lemma new_digit {x y M q a b j : ℕ} (hx : x ≡ 2 [MOD 23]) (hy : y ≡ 20 [MOD 23])
    (hg : 23 ∣ M) (he : 1+330*y^2 = 30*x*y+M*q)
    (hc : M*q+16*(j*(19*M)) ≡ 0 [MOD 23*M])
    (ha : a ≡ 1 [MOD 23*M]) (hb : b ≡ j*(19*M) [MOD 23*M]) :
    1+330*(y*a+x*b)^2 ≡ 30*(x*a+77*y*b)*(y*a+x*b) [MOD 23*M] := by
  have ht : M ∣ j*(19*M) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hx' := (ha.mul_left x).add (hb.mul_left (77*y))
  have hy' := (ha.mul_left y).add (hb.mul_left x)
  rw [mul_one] at hx' hy'
  exact (((hy'.pow 2).mul_left 330).add_left 1).trans ((shift_digit hx hy hg ht he hc).trans
    (((hx'.mul_left 30).mul hy').symm))

end Steps.Spacing
