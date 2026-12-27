import Steps.TwistCharge

/-! A degree 4(3n+1) transfer from an odd cyclic index to twice its order. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical


noncomputable def conicSize (n : ℕ) := size n * 4^(3*n+1)

lemma conicSize_pos (n : ℕ) : 0 < conicSize n :=
  Nat.mul_pos (size_pos n) (by positivity)

theorem conic_triple {B M u v D k n r : ℕ} (hn : n=2*r+1) (hk : k=2*(2*n+1))
    (hv : 0 < v) (hu : 64*((B+2)*size n+4)*v ≤ u)
    (hc : u.Coprime v) (hm : 6*(M*allowance n) ∣ v) (hd : D^k ∣ u*v*(u-v)) :
    ∃ x y T : ℕ, 0 < y ∧ y < x ∧ x.Coprime y ∧ M ∣ y ∧ B*y ≤ x ∧
      T^k ∣ x*y*(x-y) ∧ x ≤ conicSize n*u^(4*(3*n+1)) ∧
      u^6*D ≤ 48*(allowance n)^3*T := by
  have h8 : 8*v ≤ u := (Nat.mul_le_mul_right v (by omega : 8 ≤ 64*((B+2)*size n+4))).trans hu
  have h6 : 2 ∣ v := ((show 2 ∣ 6 by decide).trans (dvd_mul_right _ _)).trans hm
  have h3 : 3*(M*allowance n) ∣ v := (Nat.mul_dvd_mul (by decide : 3 ∣ 6) (dvd_refl _)).trans hm
  obtain ⟨a,b,c,hc',he,hd',ha,ha',hb,hc''⟩ := conic_data hv h8 hc h6
  obtain ⟨z,w,h,hg,hw,hm',hq⟩ := conic_lines hv h3 hc' he hd' (by omega)
  obtain ⟨hl,hz,hval⟩ := conic_range (by omega : v < u) h hq ha ha' hb hc'' hu
  rw [add_mul] at hl
  have h4 : 4*w ≤ z := by omega
  obtain ⟨U,V,h₁,h₂,hs,ht,hV,hw',hv'⟩ := close_forms h hw h4 hn
  have hr : (B+2)*V ≤ U := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < z)
    rw [mul_left_comm]
    refine (Nat.mul_le_mul_left (B+2) hw').trans ?_
    rw [show (B+2)*(size n*z^(3*n+1)*w)=(B+2)*size n*w*z^(3*n+1) by ring]
    exact Nat.mul_le_mul (by omega) hs
  rw [add_mul] at hr
  have hlt : V < U := by omega
  have hG := marked_gcd h hg h₁ h₂
  have hF := marked_charge h hg hw h4 h₁ h₂ hlt hn (rfl : 2*n+1 = _)
  have ht' := conic_collect (by omega : 0 < 2*n+1) hk hq hd hF
  let g := U.gcd V
  let x := U/g
  let y := V/g
  have hp : 0 < g := Nat.gcd_pos_of_pos_right _ hV
  have hx : g*x=U := Nat.mul_div_cancel' (Nat.gcd_dvd_left U V)
  have hy : g*y=V := Nat.mul_div_cancel' (Nat.gcd_dvd_right U V)
  have hf : g*M ∣ g*y := by
    rw [hy,mul_comm]
    exact (Nat.mul_dvd_mul (dvd_refl M) hG).trans (hm'.trans hv')
  have hpx := Nat.pos_of_mul_pos_left (by omega : 0<g*y)
  have hxy := Nat.lt_of_mul_lt_mul_left (by omega : g*y < g*x)
  obtain ⟨T,hT,hA⟩ := conic_reduce (by omega) hx hy hG (allowance_pos n) ht'
  refine ⟨x,y,T,hpx,hxy,Nat.coprime_div_gcd_div_gcd hp,Nat.dvd_of_mul_dvd_mul_left hp hf,?_,
    hT,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [hx,mul_left_comm,hy]
    omega
  · refine (Nat.le_mul_of_pos_left x hp).trans (hx.le.trans (ht.trans ?_))
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _)).trans_eq ?_
    rw [conicSize,mul_pow,pow_mul,mul_assoc]
  have hmD := Nat.mul_le_mul_right D hval
  nlinarith only [hA,hmD]

end Steps.Spacing.Mark
