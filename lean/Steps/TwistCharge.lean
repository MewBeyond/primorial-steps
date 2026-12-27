import Steps.TwistSector

/-! Collect all old divisors in one of the three factors, and reduce
    to coprime outputs while retaining a large perfect power. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical


lemma conic_collect {a b c z w s k u v D F : ℕ} (hs : 0<s) (hk : k=2*s)
    (hw : 3*w=8*(u*v*(u-v))*(u+v)) (hd : D^k ∣ u*v*(u-v))
    (hr : z*w*(z-w)*(a^2*b^2*(2*c^2))^s ∣ 8^s*F) :
    (a*b*c*D)^k ∣ 24^k*F := by
  have ht : D^k ∣ 3*w := by
    rw [hw]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  have h₁ : D^k ∣ 3*(z*w*(z-w)) := by
    rw [show 3*(z*w*(z-w))=z*(3*w)*(z-w) by ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _
  have h₂ : (a*b*c)^k ∣ (a^2*b^2*(2*c^2))^s := by
    rw [hk,pow_mul,mul_pow (a*b),mul_pow a b]
    exact pow_dvd_pow_of_dvd (Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)) _
  have h₃ : 3*8^s ∣ 24^k := by
    rw [show 24=3*8 by rfl,mul_pow]
    exact Nat.mul_dvd_mul (dvd_pow_self _ (by omega)) (pow_dvd_pow _ (by omega))
  rw [mul_pow,mul_comm]
  apply (Nat.mul_dvd_mul h₁ h₂).trans
  rw [mul_assoc]
  apply (Nat.mul_dvd_mul_left 3 hr).trans
  rw [← mul_assoc]
  exact Nat.mul_dvd_mul h₃ (dvd_refl _)

lemma conic_reduce {U V x y g L A k : ℕ}
    (hk : 0 < k) (hx : g*x=U) (hy : g*y=V) (hg : g ∣ L)
    (hl : 0<L) (hc : A^k ∣ 24^k*(U*V*(U-V))) :
    ∃ T : ℕ, T^k ∣ x*y*(x-y) ∧ A ≤ 24*L^3*T := by
  have he : A^k ∣ (24*L^3)^k*(x*y*(x-y)) := by
    apply hc.trans
    rw [← hx,← hy,← Nat.mul_sub,show g*x*(g*y)*(g*(x-y))=g^3*(x*y*(x-y)) by ring,
      ← mul_assoc,mul_pow 24]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _
      ((pow_dvd_pow_of_dvd hg _).trans (dvd_pow_self _ (by omega)))) (dvd_refl _)
  exact trim_power (by positivity) he

end Steps.Spacing.Mark
