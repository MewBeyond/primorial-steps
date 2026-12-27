import Steps.DoubleSquare

/-! Three squares and six times a square. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def FourOrbit (u v : ℕ) : Prop :=
  0 < u ∧ 2 ≤ v ∧ u.Coprime v ∧
    ∃ a b c d : ℕ, u=a^2 ∧ v=6*b^2 ∧ u+v=c^2 ∧ u+4*v=d^2

lemma FourOrbit.next {u v : ℕ} (h : FourOrbit u v) :
    ∃ U V : ℕ, FourOrbit U V ∧ v < V := by
  obtain ⟨hu,hv,hc,a,b,c,d,ha,hb,hc',hd⟩ := h
  obtain ⟨A,he,hf⟩ := two_conics u v
  let V := 4*u*v*(u+v)*(u+4*v)
  have hh : v < V := by
    have h₁ : v < 4*u*v := by nlinarith
    exact h₁.trans_le ((Nat.le_mul_of_pos_right _ (by omega : 0 < u+v)).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < u+4*v)))
  have hp : (A^2).Coprime V := two_conics_coprime hc ⟨_,hb⟩ he hf
  have hx : 0 < A^2 := by
    by_contra! hx
    have := hp.gcd_eq_one
    rw [Nat.eq_zero_of_le_zero hx,Nat.gcd_zero_left] at this
    omega
  refine ⟨A^2,V,⟨hx,by omega,hp,A,2*a*b*c*d,_,_,rfl,?_,he,hf⟩,hh⟩
  unfold V
  rw [hc',hd,ha,hb]
  ring

theorem square_orbit (B : ℕ) :
    ∃ u v : ℕ, FourOrbit u v ∧ B ≤ v := by
  induction B with
  | zero =>
    exact ⟨25,24,⟨by decide,by decide,by decide,5,2,7,11,by decide⟩,by decide⟩
  | succ B ih =>
    obtain ⟨u,v,h,hl⟩ := ih
    obtain ⟨U,V,h',hl'⟩ := h.next
    exact ⟨U,V,h',by omega⟩

lemma full_scale_dvd {x a k C : ℕ} (hc : 0 < C) (ha : 0 < a)
    (hd : a ∣ C) (hx : Full k x) : Full k (C^k*(a*x)) := by
  apply full_with hc (Nat.mul_pos ha hx.1)
  intro p hp hpx
  rcases hp.dvd_mul.mp hpx with hh|hh
  · exact Or.inl (hh.trans hd)
  exact Or.inr (dvd_mul_of_dvd_right (hx.2 _ hp hh) _)

end Steps.Spacing
