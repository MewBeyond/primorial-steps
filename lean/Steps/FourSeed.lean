import Steps.SquareOrbit

/-! Both orders of the four affine forms, with a bounded common divisor. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma FourOrbit.clear {u v : ℕ} (h : FourOrbit u v) :
    Full 2 (36*(6*v)) ∧ Full 2 (36*(u+4*v)) ∧ Full 2 (36*(2*(u+v))) ∧ Full 2 (36*(3*u)) := by
  obtain ⟨hu,hv,_,a,b,c,d,ha,hb,hc,hd⟩ := h
  have hf {x y : ℕ} (hx : 0 < x) (he : x=y^2) : Full 2 x := by
    rw [he] at hx ⊢
    exact full_power (by nlinarith)
  refine ⟨?_,full_mul (full_power (by decide : 0 < 6)) (hf (by omega) hd),
    full_scale_dvd (C := 6) (by decide) (by decide) (by decide) (hf (by omega) hc),
    full_scale_dvd (C := 6) (by decide) (by decide) (by decide) (hf hu ha)⟩
  exact full_mul (full_power (by decide : 0 < 6)) (hf (y := 6*b) (by omega) (by rw [hb];ring))

lemma FourOrbit.order {u v : ℕ} (h : FourOrbit u v) :
    ∃ N d : ℕ, 0 < N ∧ 0 < d ∧ v ≤ N+3*d ∧ N.gcd d ≤ 6 ∧
      Full 2 (36*N) ∧ Full 2 (36*(N+d)) ∧ Full 2 (36*(N+2*d)) ∧ Full 2 (36*(N+3*d)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.clear
  obtain ⟨hu,hv,hc,_⟩ := h
  have hn : u ≠ 2*v := by
    intro he
    have hg := hc.gcd_eq_one
    rw [he,Nat.gcd_eq_right (dvd_mul_left _ _)] at hg
    omega
  have hh (g : ℕ) (ha : g ∣ 6*v) (hb : g ∣ 3*u) : g ≤ 6 := by
    have hx : g ∣ 6*u := by rw [show 6*u=2*(3*u) by ring];exact dvd_mul_of_dvd_right hb _
    have hg := Nat.dvd_gcd hx ha
    rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at hg
    exact Nat.le_of_dvd (by decide) hg
  rcases lt_or_gt_of_ne hn with he|he
  · let d := 2*v-u
    have hd : u+d=2*v := by unfold d;omega
    refine ⟨3*u,d,by omega,by omega,by omega,?_,h₄,?_,?_,?_⟩
    · apply hh _ _ (Nat.gcd_dvd_left _ _)
      rw [show 6*v=3*u+3*d by omega]
      exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
    · rwa [show 3*u+d=2*(u+v) by omega]
    · rwa [show 3*u+2*d=u+4*v by omega]
    rwa [show 3*u+3*d=6*v by omega]
  let d := u-2*v
  have hd : d+2*v=u := by unfold d;omega
  refine ⟨6*v,d,by omega,by omega,by omega,?_,h₁,?_,?_,?_⟩
  · apply hh _ (Nat.gcd_dvd_left _ _)
    rw [show 3*u=6*v+3*d by omega]
    exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
  · rwa [show 6*v+d=u+4*v by omega]
  · rwa [show 6*v+2*d=2*(u+v) by omega]
  rwa [show 6*v+3*d=3*u by omega]

theorem four_seed : Attains 4 2 Nat.gcd 0 (0+1) := by
  refine ⟨216,by decide,fun B _ => ?_⟩
  obtain ⟨u,v,h,hv⟩ := square_orbit B
  obtain ⟨N,d,hn,hd,hl,hg,h₁,h₂,h₃,h₄⟩ := h.order
  refine ⟨36*N,36*d,by positivity,by positivity,?_,?_,?_⟩
  · change B ≤ 36*N+3*(36*d)
    omega
  · intro i hi
    rw [mul_left_comm i,← mul_add]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · simpa using h₁
    · simpa using h₂
    · exact h₃
    exact h₄
  rw [Nat.gcd_mul_left,pow_one,pow_zero,mul_one]
  omega

end Steps.Spacing
