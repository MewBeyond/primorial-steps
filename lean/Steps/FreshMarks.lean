import Steps.RemoveContent

/-! One cycle with arbitrary prescribed divisibility on the short side. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

theorem rotate_triple {B M u v D k n r : ℕ} (hn : n=2*r+1) (hk : k=2*n+1)
    (hv : 0 < v) (hu : ((B+2)*size n+4)*v ≤ u)
    (hc : u.Coprime v) (hm : M*allowance n ∣ v) (hd : D^k ∣ u*v*(u-v)) :
    ∃ x y T : ℕ, 0 < y ∧ y < x ∧ x.Coprime y ∧ M ∣ y ∧ B*y ≤ x ∧
      T^k ∣ x*y*(x-y) ∧ x ≤ size n*u^(3*n+1) ∧ u^3*D ≤ 16*(allowance n)^3*T := by
  let a := u+v
  let b := u-2*v
  let c := a+b
  rw [add_mul] at hu
  have hg : 4*v ≤ u := by omega
  have h : Lines u v a b c := ⟨rfl,by unfold b;omega,rfl⟩
  obtain ⟨U,V,h₁,h₂,hs,ht,hV,hw,hv'⟩ := close_forms h hv hg hn
  have hb : (B+2)*V ≤ U := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < u)
    rw [mul_left_comm]
    refine (Nat.mul_le_mul_left (B+2) hw).trans ?_
    rw [show (B+2)*(size n*u^(3*n+1)*v)=(B+2)*size n*v*u^(3*n+1) by ring]
    exact Nat.mul_le_mul (by omega) hs
  rw [add_mul] at hb
  have hl : V < U := by omega
  have hq := marked_gcd h hc h₁ h₂
  have hr := marked_charge h hc hv hg h₁ h₂ hl hn hk
  obtain ⟨x,y,T,hx,hy,hg',hm',hb',hT,he,ha⟩ :=
    remove_content (B := B) (by omega) hV hl (by omega) (hm.trans hv') hq
      (allowance_pos n) hr hd
  refine ⟨x,y,T,hx,hy,hg',hm',hb',hT,he.trans ht,?_⟩
  have hh := Nat.mul_le_mul_right D (h.budget hg).1
  nlinarith only [ha,hh]

def MarkedTriples (k p e : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ M B : ℕ, 0 < M → 1 ≤ B → ∃ u v D : ℕ, 0 < v ∧ v < u ∧
    u.Coprime v ∧ M ∣ v ∧ B*v ≤ u ∧ D^k ∣ u*v*(u-v) ∧ u^p ≤ C*D^e

lemma initial (k : ℕ) : MarkedTriples k 0 1 := by
  refine ⟨1,by decide,fun M B hm hb => ?_⟩
  have hh := Nat.le_mul_of_pos_left M hb
  refine ⟨1+B*M,M,1,hm,by omega,?_,dvd_refl _,by omega,by simp,by simp⟩
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_right_left,Nat.gcd_one_left]

lemma MarkedTriples.forget {k p e : ℕ} (h : MarkedTriples k p e) : ThreeMarks 0 k p e := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun B => h 2 B (by decide)⟩

end Steps.Spacing.Mark
