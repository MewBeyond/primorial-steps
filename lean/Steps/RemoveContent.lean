import Steps.OddForms

/-! Passage to the primitive pair, losing only a fixed multiplier. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

lemma trim_power {A F T k : ℕ} (ht : 0 < T) (h : A^k ∣ T^k*F) :
    ∃ D : ℕ, D^k ∣ F ∧ A ≤ T*D := by
  let g := A.gcd T
  let a := A/g
  let t := T/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ ht
  have ha : g*a=A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A T)
  have hs : g*t=T := Nat.mul_div_cancel' (Nat.gcd_dvd_right A T)
  have hc : a.Coprime t := Nat.coprime_div_gcd_div_gcd hg
  have hd : g^k*a^k ∣ g^k*(t^k*F) := by rw [← mul_assoc,← mul_pow,← mul_pow,ha,hs];exact h
  have he := (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hg) hd)
  exact ⟨a,((hc.pow_left k).pow_right k).dvd_of_dvd_mul_left he,
    ha.ge.trans (Nat.mul_le_mul_right _ (Nat.gcd_le_right _ ht))⟩

lemma remove_content {U V u v A D k M L B : ℕ} (hk : 0 < k) (hv : 0 < V) (hl : V < U)
    (hb : B*V ≤ U) (hd : M*L ∣ V) (hg : U.gcd V ∣ L) (hL : 0 < L)
    (hc : u*v*(u-v)*A^k ∣ 8^k*(U*V*(U-V))) (hh : D^k ∣ u*v*(u-v)) :
    ∃ x y T : ℕ, 0 < y ∧ y < x ∧ x.Coprime y ∧ M ∣ y ∧ B*y ≤ x ∧
      T^k ∣ x*y*(x-y) ∧ x ≤ U ∧ A*D ≤ 8*L^3*T := by
  let g := U.gcd V
  let x := U/g
  let y := V/g
  have hp : 0 < g := Nat.gcd_pos_of_pos_right _ hv
  have hx : g*x=U := Nat.mul_div_cancel' (Nat.gcd_dvd_left U V)
  have hy : g*y=V := Nat.mul_div_cancel' (Nat.gcd_dvd_right U V)
  have hf : g*M ∣ g*y := by
    rw [hy,mul_comm]
    exact (Nat.mul_dvd_mul (dvd_refl M) hg).trans hd
  have ht : (A*D)^k ∣ (8*L^3)^k*(x*y*(x-y)) := by
    rw [mul_pow A,mul_comm (A^k)]
    refine (Nat.mul_dvd_mul hh (dvd_refl _)).trans (hc.trans ?_)
    rw [← hx,← hy,← Nat.mul_sub,show g*x*(g*y)*(g*(x-y))=g^3*(x*y*(x-y)) by ring,
      ← mul_assoc,mul_pow 8]
    apply Nat.mul_dvd_mul _ (dvd_refl _)
    apply Nat.mul_dvd_mul (dvd_refl _)
    exact (pow_dvd_pow_of_dvd hg _).trans (dvd_pow_self _ (by omega))
  obtain ⟨T,hT,ha⟩ := trim_power (by positivity) ht
  refine ⟨x,y,T,Nat.pos_of_mul_pos_left (by omega : 0 < g*y),
    Nat.lt_of_mul_lt_mul_left (by omega : g*y < g*x),Nat.coprime_div_gcd_div_gcd hp,
    Nat.dvd_of_mul_dvd_mul_left hp hf,?_,hT,
    (Nat.le_mul_of_pos_left _ hp).trans_eq hx,ha⟩
  apply Nat.le_of_mul_le_mul_left _ hp
  rwa [hx,mul_left_comm,hy]

end Steps.Spacing.Mark
