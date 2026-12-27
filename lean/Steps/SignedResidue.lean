import Steps.IntegralShift

/-! A non-negative representative for a linear congruence. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial

lemma residue {m : ℕ} (hm : 0 < m) (a : ℤ) :
    ∃ t : ℕ, t < m ∧ t ≡ a [ZMOD (m:ℤ)] := by
  letI : NeZero m := ⟨hm.ne'⟩
  exact ⟨(a : ZMod m).val,ZMod.val_lt _,by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]⟩

lemma solve_linear {m : ℕ} {a : ℤ} (hm : 0 < m) (h : IsCoprime a (m:ℤ)) (b : ℤ) :
    ∃ t : ℕ, t < m ∧ a*t ≡ b [ZMOD (m:ℤ)] := by
  obtain ⟨u,v,hu⟩ := h
  obtain ⟨t,ht,he⟩ := residue hm (u*b)
  refine ⟨t,ht,(he.mul_left _).trans (Int.modEq_iff_dvd.mpr ⟨v*b,?_⟩)⟩
  have hh := congrArg (fun z : ℤ => z*b) hu
  dsimp only at hh
  nlinarith only [hh]

lemma coprime_shift {m a b : ℤ} (h : IsCoprime a m) (he : a ≡ b [ZMOD m]) :
    IsCoprime b m := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp he
  rw [show b = a+m*t by omega]
  exact h.add_mul_left_left _

end Steps.Grid
