import Steps.OrderAtZero

/-! Two integer specializations and the additional factor at odd index. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical
open Polynomial

noncomputable section

lemma evaluated_Z {a b c : ℤ} (he : a+b+c=0) (n : ℕ) :
    eval a (Z b n)=cyc a b c n := by
  have hc : c= -(a+b) := by omega
  change evalRingHom a (cyc X (C b) (-(X+C b)) n)=_
  rw [cyc_map,map_neg,map_add,hc]
  simp

theorem cyc_power {a b c : ℤ} (he : a+b+c=0) (hb : b ≠ 0) (n : ℕ) :
    a^(2*n+1) ∣ cyc a b c n := by
  have ht := (evalRingHom a).map_dvd (z_power hb n)
  rw [map_pow] at ht
  change (eval a X)^(2*n+1) ∣ eval a (Z b n) at ht
  simpa only [eval_X,evaluated_Z he] using ht

lemma evaluated_flow {a b c : ℤ} (he : a+b+c=0) (n : ℕ) :
    ∃ w : ℤ, 2*(a^2+a*b+b^2)*w =
      (3*(n+1:ℤ)+1)*(2*a+b)*cyc a b c (n+1) -
      (gain (n+1):ℤ)*b*tri a b c*cyc a b c n := by
  have ht := congrArg (evalRingHom a) (flow_main b n)
  simp only [map_mul,map_add,map_sub,map_ofNat,map_natCast,map_one,coe_evalRingHom,
    eval_X,eval_C,evaluated_Z he] at ht
  have hh : eval a (radius b)=a^2+a*b+b^2 := by simp [radius]
  have hc : eval a (E b)=tri a b c := by
    rw [show c= -(a+b) by omega]
    simp [E,tri]
  rw [hh,hc] at ht
  exact ⟨_,ht⟩

lemma cyc_odd (a b c : ℤ) (r : ℕ) : b-c ∣ cyc a b c (2*r+1) := by
  induction r with
  | zero => exact dvd_mul_left _ _
  | succ r ih =>
    rw [show 2*(r+1)+1=2*r+1+2 by omega,cyc]
    apply dvd_add _ (dvd_mul_of_dvd_right ih _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _

end

end Steps.Spacing.Mark
