import Steps.ClearThree

/-! Bounded common divisor for three cubefull terms. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma CubeOrbit.clear {x y : ℤ} (h : CubeOrbit x y) :
    ∃ a b : ℕ, (x+y).natAbs ≤ a+b ∧ a.Coprime b ∧ a ≠ b ∧
      Full 3 (126^3*a) ∧ Full 3 (126^3*b) ∧ Full 3 (126^3*(a+b)) := by
  have hn := h.different
  obtain ⟨hc,hx,hy,hs,a,b,c,ha,hb,hq⟩ := h
  have h₁ (w z : ℤ) (hw : w=z^3) (hp : ¬2 ∣ w) : Full 3 (126^3*w.natAbs) := by
    have hh : z ≠ 0 := by
      intro he
      rw [he] at hw
      norm_num at hw
      exact hp (hw ▸ (dvd_zero _))
    rw [hw,Int.natAbs_pow]
    exact full_mul (full_power (by decide)) (full_power (Int.natAbs_pos.mpr hh))
  have hu := h₁ x a ha hx
  have hv := h₁ y b hb hy
  have ht : Full 3 (126^3*(x+y).natAbs) := by
    have hh : c ≠ 0 := by
      intro he
      rw [he] at hq
      norm_num at hq
      exact hs hq
    rw [hq,Int.natAbs_mul,Int.natAbs_pow]
    exact full_scale_dvd (by decide) (by decide) (by decide) (full_power (Int.natAbs_pos.mpr hh))
  rcases (show x.natAbs+y.natAbs=(x+y).natAbs ∨ x.natAbs+(x+y).natAbs=y.natAbs ∨
    y.natAbs+(x+y).natAbs=x.natAbs by omega) with he|he|he
  · exact ⟨_,_,he.ge,hc,hn,hu,hv,by rwa [he]⟩
  · refine ⟨x.natAbs,(x+y).natAbs,by omega,?_,by omega,hu,ht,by rwa [he]⟩
    rw [← he,add_comm x.natAbs] at hc
    exact Nat.coprime_add_self_right.mp hc
  refine ⟨y.natAbs,(x+y).natAbs,by omega,?_,by omega,hv,ht,by rwa [he]⟩
  rw [← he,add_comm y.natAbs] at hc
  exact Nat.coprime_add_self_left.mp hc |>.symm

theorem three_seed : Attains 3 3 Nat.gcd 0 (0+2) := by
  refine ⟨(2*(2*126)^3)^2,by decide,fun B _ => ?_⟩
  obtain ⟨x,y,h,hB⟩ := cube_orbit B
  obtain ⟨a,b,hl,hc,hn,ha,hb,hh⟩ := h.clear
  obtain ⟨N,d,hN,hd,ht,hr,hg⟩ := clear_three (by decide) ha hb hh hc hn
  refine ⟨N,d,hN,hd,hB.trans (hl.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans ht)),hr,?_⟩
  rw [pow_zero,mul_one]
  exact Nat.pow_le_pow_left hg _

end Steps.Spacing
