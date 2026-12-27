import Steps.CyclicCharge

/-! The signed identity and the two size estimates on one input sector. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

theorem close_forms {a b c u v n r : ℕ}
    (h : Lines u v a b c) (hv : 0 < v) (hu : 4*v ≤ u) (hn : n=2*r+1) :
    ∃ U V : ℕ, cyc (a:ℤ) b (-c) n=U ∧ cyc (-(c:ℤ)) a b n= -V ∧
      u^(3*n+1) ≤ U ∧ U ≤ size n*u^(3*n+1) ∧ 0 < V ∧
      u*V ≤ size n*u^(3*n+1)*v ∧ v ∣ V := by
  obtain ⟨_,hd,ht,ha,_,_⟩ := h.signed
  obtain ⟨hg,he,hq,hq',hl,hh,hc⟩ := h.budget hu
  obtain ⟨he₁,he₂,he₃⟩ := h
  let q := 27*v*u*(u-v)
  let e := a*b*c
  let U := grow q e a (2*a^3*(b+c)) n
  let V := grow q e c (2*c^3*(3*v)) n
  have hx : (tri (a:ℤ) b (-c))^2=(e:ℤ)^2 := by rw [ht,neg_sq]
  have h₁ : cyc (a:ℤ) b (-c) n=U := by
    rw [convert_form (σ := 1) (a := a) (b := 2*a^3*(b+c)) hd hx (by ring)
      (by push_cast;ring) n,one_mul]
  have h₂ : cyc (-(c:ℤ)) a b n= -V := by
    have hx' : (tri (-(c:ℤ)) a b)^2=(e:ℤ)^2 := by
      rw [tri_turn (b:ℤ) (-c:ℤ) a,tri_turn (a:ℤ) b (-c),hx]
    have hd' : disc (-(c:ℤ)) a b= -(q:ℤ) := by
      rw [disc_turn (b:ℤ) (-c) a,disc_turn (a:ℤ) b (-c),hd]
    rw [convert_form (σ := -1) (a := c) (b := 2*c^3*(3*v)) hd' hx' (by ring)
      (by rw [ha];push_cast;ring) n,neg_one_mul]
  have hpos : 0 < c := by omega
  have hup : 0 < u^3 := Nat.pow_pos (by omega)
  refine ⟨U,V,h₁,h₂,grow_lower hg (by omega) hl n,grow_upper hq' he (by omega) hh n,
    grow_pos (by omega) hpos (by positivity) n,?_,?_⟩
  · unfold V
    rw [hn]
    exact grow_narrow (by omega) hq he (by omega) hc r
  have hz : (v:ℤ) ∣ cyc (-(c:ℤ)) a b n := by
    rw [hn]
    exact (show (v:ℤ) ∣ a-b by rw [ha];exact dvd_mul_left _ _).trans (cyc_odd _ _ _ _)
  rw [h₂,dvd_neg] at hz
  exact Int.ofNat_dvd.mp hz

end Steps.Spacing.Mark
