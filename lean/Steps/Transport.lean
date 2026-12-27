import Steps.PowerSpread

/-! A sequence of coprime triples with a large kth-power divisor in
    the product. The two exponents are kept as integers. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def ThreeMarks (h k p e : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ B : ℕ, 1 ≤ B → ∃ u v D : ℕ, 0 < v ∧ v < u ∧
    u.Coprime v ∧ h+2 ∣ v ∧ B*v ≤ u ∧ D^k ∣ u*v*(u-v) ∧ u^p ≤ C*D^e

lemma first_marks (h k : ℕ) : ThreeMarks h k 0 1 := by
  refine ⟨1,by decide,fun B hb => ?_⟩
  let v := h+2
  have hv : 0 < v := by unfold v;omega
  have hh := Nat.le_mul_of_pos_left v hb
  refine ⟨1+B*v,v,1,hv,by omega,?_,dvd_refl _,by omega,by simp,by simp⟩
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_right_left,Nat.gcd_one_left]

lemma triple_power {X Y D k : ℕ} (hy : Y < X)
    (hd : D^k ∣ X^k-Y^k) :
    (X*Y*D)^k ∣ X^k*(X^k-Y^k)*(X^k-(X^k-Y^k)) := by
  rw [Nat.sub_sub_self (Nat.pow_le_pow_left hy.le _),mul_right_comm (X^k),mul_pow,mul_pow]
  exact Nat.mul_dvd_mul (dvd_refl _) hd

lemma gap_coprime {X Y k : ℕ} (hy : Y < X) (hc : X.Coprime Y) :
    (X^k).Coprime (X^k-Y^k) := by
  have hh := ((hc.pow_left k).pow_right k).gcd_eq_one
  apply Nat.coprime_of_dvd
  intro p hp hu hv
  have ht : p ∣ Y^k := by
    apply (Nat.dvd_add_left hv).mp
    rwa [Nat.add_sub_of_le (Nat.pow_le_pow_left hy.le k)]
  exact hp.not_dvd_one (hh ▸ Nat.dvd_gcd hu ht)

lemma cost_rise {u X Y R C D k p e : ℕ} (hd : u^p ≤ C*D^e)
    (hx : X ≤ 2*u^k) (hy : Y < X) (hz : u^k ≤ 2^(k+1)*Y) (hr : u^2 ≤ 2*R) :
    (X^k)^(p+(2*k+2)*e) ≤
      (2^k)^(p+(2*k+2)*e)*(C*(2^(k+1)*2^(k+1)*2)^e)^(k^2) *
      (X*Y*(D*R))^(k^2*e) := by
  let c := 2^(k+1)*2^(k+1)*2
  have ht : u^(2*k+2) ≤ c*(X*Y*R) := by
    rw [pow_add,two_mul,pow_add]
    refine (Nat.mul_le_mul (Nat.mul_le_mul (hz.trans (Nat.mul_le_mul_left _ hy.le)) hz)
      hr).trans_eq ?_
    unfold c
    ring
  have hs : u^(p+(2*k+2)*e) ≤ C*c^e*(X*Y*(D*R))^e := by
    rw [pow_add,pow_mul]
    refine (Nat.mul_le_mul hd (Nat.pow_le_pow_left ht e)).trans_eq ?_
    simp only [mul_pow]
    ring
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hx k) (p+(2*k+2)*e)).trans ?_
  rw [mul_pow,← pow_mul,mul_pow,show k*k=k^2 by ring,pow_right_comm u, mul_assoc,
    pow_mul _ (k^2) e,pow_right_comm (X*Y*(D*R)) (k^2) e,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)

end Steps.Spacing
