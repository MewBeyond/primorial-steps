import Steps.DoubleCube

/-! The sum grows in absolute value at every step. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def CubeOrbit (x y : ℤ) : Prop :=
  x.natAbs.Coprime y.natAbs ∧ (¬2 ∣ x) ∧ (¬2 ∣ y) ∧ x+y ≠ 0 ∧
  ∃ a b c : ℤ, x=a^3 ∧ y=b^3 ∧ x+y=126*c^3

lemma CubeOrbit.different {x y : ℤ} (h : CubeOrbit x y) : x.natAbs ≠ y.natAbs := by
  obtain ⟨hc,_,_,hs,a,b,c,_,_,he⟩ := h
  intro ht
  have hg := hc.gcd_eq_one
  rw [ht,Nat.gcd_self] at hg
  omega

lemma CubeOrbit.next {x y : ℤ} (h : CubeOrbit x y) :
    ∃ X Y : ℤ, CubeOrbit X Y ∧ (x+y).natAbs < (X+Y).natAbs := by
  have hn := h.different
  obtain ⟨hc,hx,hy,hs,a,b,c,ha,hb,he⟩ := h
  have h3 : 3 ∣ x+y := ⟨42*c^3,by rw [he];ring⟩
  have hd : 2 ≤ (x-y).natAbs := by omega
  have hp : 1 < (x-y).natAbs^3 := one_lt_pow₀ hd (by decide)
  have hl : (x+y).natAbs < (x*(x+2*y)^3 + -(y*(2*x+y)^3)).natAbs := by
    rw [cube_identity,Int.natAbs_mul,Int.natAbs_pow]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp (Int.natAbs_pos.mpr hs)
  refine ⟨_,_,⟨coprime_dup hc h3,odd_dup hx,?_,Int.natAbs_pos.mp (by omega),
    a*(x+2*y),-(b*(2*x+y)),c*(x-y),?_,?_,?_⟩,hl⟩
  · rw [dvd_neg,add_comm]
    exact odd_dup hy
  · rw [mul_pow,← ha]
  · rw [neg_pow, mul_pow,← hb]
    norm_num
  rw [cube_identity,he,mul_pow,mul_assoc]

theorem cube_orbit (B : ℕ) :
    ∃ x y : ℤ, CubeOrbit x y ∧ B ≤ (x+y).natAbs := by
  induction B with
  | zero =>
    exact ⟨1,125,⟨by decide,by decide,by decide,by decide,1,5,1,by decide⟩,by decide⟩
  | succ B ih =>
    obtain ⟨x,y,h,hl⟩ := ih
    obtain ⟨X,Y,h',hl'⟩ := h.next
    exact ⟨X,Y,h',by omega⟩

end Steps.Spacing
