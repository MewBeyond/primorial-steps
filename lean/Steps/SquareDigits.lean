import Steps.StepDigits

/-! Extra square divisors in the third or the fourth term. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

theorem lift5 (n : ℕ) :
    ∃ x y : ℕ, x^2 = 1+8*y^2 ∧ 0 < y ∧ x ≡ 3 [MOD 5] ∧ y ≡ 1 [MOD 5] ∧
      5^(n+1) ∣ x^2+1 := by
  induction n with
  | zero => exact ⟨3,1,by decide,by decide,by decide,by decide,by decide⟩
  | succ n ih =>
    let M := 5^(n+1)
    have hg : 5 ∣ M := dvd_pow_self _ (by omega)
    obtain ⟨x,y,he,hy,hx',hy',q,hq⟩ := ih
    obtain ⟨X,Y,hn,hp,hX,hY,hc,_⟩ := shifted_unit hg (steps5 n) he hy (3*q)
    refine ⟨X,Y,hn,hp,hX.trans hx',hY.trans hy',?_⟩
    rw [_root_.pow_succ']
    apply Nat.modEq_zero_iff_dvd.mp
    apply ((hc.pow 2).add_right 1).trans
    have hm : 48*x*y ≡ 144 [MOD 5] := (hx'.mul_left 48).mul hy'
    have hr : M^2 ≡ 0 [MOD 5*M] := by
      rw [sq]
      exact Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul hg (dvd_refl _))
    calc
      _ = (x^2+1)+48*x*y*M*q+(24*y*q)^2*M^2 := by ring
      _ ≡ M*q+144*M*q+(24*y*q)^2*0 [MOD 5*M] := by
        rw [hq]
        exact (((hm.mul_right' M).mul_right q).add_left _).add (hr.mul_left _)
      _ ≡ 0 [MOD 5*M] := Nat.modEq_zero_iff_dvd.mpr ⟨29*q,by ring⟩

theorem lift11 (n : ℕ) :
    ∃ x y : ℕ, x^2 = 1+3*y^2 ∧ 0 < y ∧ x ≡ 7 [MOD 11] ∧
      3*y ≡ 1 [MOD 11^(n+1)] := by
  induction n with
  | zero => exact ⟨7,4,by decide,by decide,by decide,by decide⟩
  | succ n ih =>
    let M := 11^(n+1)
    have hg : 11 ∣ M := dvd_pow_self _ (by omega)
    obtain ⟨x,y,he,hy,hx',hr⟩ := ih
    obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 3*y)).mp hr.symm
    obtain ⟨X,Y,hn,hp,hX,_,_,hc⟩ := shifted_unit hg (steps11 n) he hy q
    change 3*y-1 = M*q at hq
    have hq' : 3*y=1+M*q := by omega
    refine ⟨X,Y,hn,hp,hX.trans hx',?_⟩
    rw [_root_.pow_succ']
    apply (hc.mul_left 3).trans
    calc
      _ = 1+M*q+3*(x*M)*q := by rw [mul_add,hq'];ring
      _ ≡ 1+M*q+3*(7*M)*q [MOD 11*M] := (((hx'.mul_right' M).mul_left 3).mul_right q).add_left _
      _ = 1+(11*M)*(2*q) := by ring
      _ ≡ 1 [MOD 11*M] := by
        simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_right (11*M) (2*q))).add_left 1

end Steps.Spacing
