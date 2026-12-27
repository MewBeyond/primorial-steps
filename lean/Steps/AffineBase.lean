import Steps.SignGrowth

/-! An admissible centre in any progression and a crude upper exponent. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial
open Filter

lemma power_bound (F : ℤ[X]) :
    ∃ e : ℕ, ∀ᶠ x : ℕ in atTop, (F.eval (x:ℤ)).natAbs ≤ x^e := by
  induction F using Polynomial.induction_on with
  | C a =>
    refine ⟨1,?_⟩
    filter_upwards [eventually_ge_atTop a.natAbs] with x hx
    simpa using hx
  | add p r ih ig =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := ig
    refine ⟨max b c+1,?_⟩
    filter_upwards [hb,hc,eventually_ge_atTop 2] with x hx hy hz
    have ha := hx.trans (Nat.pow_le_pow_right (by omega : 0 < x) (le_max_left b c))
    have he := hy.trans (Nat.pow_le_pow_right (by omega : 0 < x) (le_max_right b c))
    rw [eval_add,pow_succ]
    refine (Int.natAbs_add_le ..).trans ((Nat.add_le_add ha he).trans ?_)
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ hz
  | monomial n c ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e+1,?_⟩
    filter_upwards [he] with x hx
    rw [pow_succ,← mul_assoc,eval_mul,eval_X,Int.natAbs_mul,Int.natAbs_natCast,pow_succ]
    exact Nat.mul_le_mul_right x hx

lemma nonconstant {F : ℤ[X]} (h : 2 ≤ F.natDegree) : derivative F ≠ 0 := by
  intro hd
  have he := coeff_derivative F (F.natDegree-1)
  rw [hd,coeff_zero,Nat.sub_add_cancel (by omega),coeff_natDegree] at he
  have hn := leadingCoeff_ne_zero.mpr (show F ≠ 0 by intro hh;rw [hh,natDegree_zero] at h;omega)
  exact (mul_ne_zero hn (by positivity)) he.symm

lemma affine_base {F : ℤ[X]} {a m : ℕ} (hm : 0 < m) (h : 2 ≤ F.natDegree) :
    ∃ c : ℕ, c ≡ a [MOD m] ∧ (derivative F).eval (c:ℤ) ≠ 0 ∧
      ∃ s : ℤ, 0 < s*F.eval (c:ℤ) ∧
        ∀ u : ℤ, ∀ᶠ x : ℕ in atTop, u*x ≤ s*F.eval (x:ℤ) := by
  obtain ⟨s,hs⟩ := dominates h
  obtain ⟨y,hy⟩ := sign_stable _ (nonconstant h)
  obtain ⟨t,ht⟩ := eventually_atTop.1 ((hs 1).and hy)
  have hb : t < a+m*(t+1) := by nlinarith
  obtain ⟨hc,hd⟩ := ht _ hb.le
  refine ⟨a+m*(t+1),?_,?_,s,by omega,hs⟩
  · simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m (t+1))).add_left a
  intro h'
  rw [h',mul_zero] at hd
  omega

end Steps.Grid
