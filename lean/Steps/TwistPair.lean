import Steps.OddGcd

/-! A rational conic above three inputs of the cyclic map. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical


lemma conic_coprime {u v a b : ℕ} (hc : u.Coprime v) (hv : 2 ∣ v)
    (ha : a=b+4*u*v) (hb : b+2*u*v+v^2=u^2) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  have hh (hu : p ∣ u) (hw : p ∣ v) : False :=
    hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hu hw)
  have hd : p ∣ 4*u*v := (Nat.dvd_add_right hy).mp (ha ▸ hx)
  have aux (hw : p ∣ v) : False := by
    apply hh _ hw
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [← hb]
    exact dvd_add (dvd_add hy (dvd_mul_of_dvd_right hw _)) (hw.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
  rcases hp.dvd_mul.mp hd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact aux ((hp.dvd_of_dvd_pow (show p ∣ 2^2 from h)).trans hv)
    have hs : p ∣ u^2 := h.trans (dvd_pow_self u (by decide : 2 ≠ 0))
    have ht : p ∣ b+2*u*v := dvd_add hy (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    exact hh h (hp.dvd_of_dvd_pow ((Nat.dvd_add_right ht).mp (hb.symm ▸ hs)))
  exact aux h

lemma conic_data {u v : ℕ} (hv : 0<v) (hu : 8*v ≤ u) (hc : u.Coprime v) (he : 2 ∣ v) :
    ∃ a b c : ℕ, a.Coprime b ∧ a^2+b^2=2*c^2 ∧
      a^2=b^2+8*(u*v*(u-v))*(u+v) ∧
      a ≤ 2*u^2 ∧ u^2 ≤ a ∧ u^2 ≤ 2*b ∧ u^2 ≤ c := by
  have ht : 2*u*v+v^2 ≤ u^2 := by nlinarith
  let b := u^2-(2*u*v+v^2)
  let a := b+4*u*v
  let c := u^2+v^2
  have hb : b+2*u*v+v^2=u^2 := by unfold b;omega
  have ha : a=b+4*u*v := rfl
  have hd : u-v+v=u := Nat.sub_add_cancel (by omega)
  have ht' : 2*(2*u*v+v^2) ≤ u^2 := by nlinarith
  have hl : 4*u*v ≤ u^2 := by nlinarith
  refine ⟨a,b,c,conic_coprime hc he ha hb,?_,?_,by omega,?_,by omega,by unfold c;omega⟩
  · unfold c
    rw [ha]
    zify at hb ⊢
    have h : (b:ℤ)=u^2-2*u*v-v^2 := by linarith
    rw [h]
    ring
  · rw [ha]
    zify [show v ≤ u by omega] at hb ⊢
    have h : (b:ℤ)=u^2-2*u*v-v^2 := by linarith
    rw [h]
    ring
  nlinarith

end Steps.Spacing.Mark
