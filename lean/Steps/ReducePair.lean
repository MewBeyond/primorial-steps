import Steps.ClearGenerator

/-! Every root of the generator polynomial outside a fixed set yields two simple roots. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid

lemma simple {F : ℤ[X]} {R : ℤ} {p x : ℕ} (h : Bezout F R) (hc : IsCoprime R (p:ℤ))
    (hx : (p:ℤ) ∣ F.eval x) : SimpleAt F p x := by
  obtain ⟨u,v,he⟩ := h x
  obtain ⟨a,b,hb⟩ := hc
  obtain ⟨y,hy⟩ := hx
  refine ⟨⟨y,hy⟩,a*v,a*u*y+b,?_⟩
  rw [hy] at he
  rw [← he] at hb
  linear_combination hb

lemma two_simple {F : ℤ[X]} {R : ℤ} {p u v w a b c : ℕ} {r s t y i j l : ℚ}
    (hp : p.Prime) (h : Bezout F R) (hc : IsCoprime R (p:ℤ))
    (hu : Red p r u) (hv : Red p s v) (hw : Red p t w) (hz : Red p y 0)
    (ha : Red p i a) (hb : Red p j b) (hd : Red p l c)
    (h₁ : (F.map (Int.castRingHom ℚ)).eval r = y*i)
    (h₂ : (F.map (Int.castRingHom ℚ)).eval s = y*j)
    (h₃ : t*(r-s)-1 = y*l) : Split F p := by
  have h₄ := hu.evaluate F
  have h₅ := hv.evaluate F
  have h₆ := (hw.mul (hu.sub hv)).sub (Red.integer p 1)
  rw [h₁] at h₄
  rw [h₂] at h₅
  rw [Int.cast_one,h₃] at h₆
  have e₁ := h₄.unique (hz.mul ha)
  have e₂ := h₅.unique (hz.mul hb)
  have e₃ := h₆.unique (hz.mul hd)
  rw [zero_mul] at e₁ e₂ e₃
  refine ⟨hp,u,v,simple h hc (Int.modEq_zero_iff_dvd.mp e₁),
    simple h hc (Int.modEq_zero_iff_dvd.mp e₂),fun he => ?_⟩
  have h₇ := ((Int.natCast_modEq_iff.mpr he).sub (Int.ModEq.refl (v:ℤ))).mul_left (w:ℤ)
  rw [sub_self,mul_zero] at h₇
  have h₈ := Int.modEq_iff_dvd.mp (e₃.symm.trans (h₇.sub (Int.ModEq.refl 1)))
  rw [zero_sub,sub_zero,dvd_neg] at h₈
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_one] using h₈))

end Steps.Factors
