import Steps.PositiveModel

/-! Fixing an arbitrary output residue costs only a progression on the input. -/

namespace Steps.Lifting

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors

lemma element_lift {a c m x : ℕ} {Z : ℤ[X]} {z d : ℤ} (hd : 0 < d)
    (hz : Z.eval (c:ℤ) = d*(a+m*z)) (hp : 0 < Z.eval (x:ℤ))
    (hx : x ≡ c [MOD m*d.natAbs]) :
    ∃ y : ℕ, y ≡ a [MOD m] ∧ Z.eval (x:ℤ) = d*y := by
  have he := respects Z (Int.natCast_modEq_iff.mpr hx.symm)
  rw [Nat.cast_mul,Int.natAbs_of_nonneg hd.le] at he
  obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.mp he
  let w := (a:ℤ)+m*(z+i)
  have ht : Z.eval (x:ℤ) = d*w := by
    unfold w
    rw [hz] at hi
    linear_combination hi
  have hw : 0 < w := pos_of_mul_pos_right (by rwa [← ht] : 0 < d*w) hd.le
  refine ⟨w.natAbs,?_,by rwa [Int.natAbs_of_nonneg hw.le]⟩
  rw [← Int.natCast_modEq_iff,Int.natAbs_of_nonneg hw.le]
  unfold w
  simpa using (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (m:ℤ) (z+i))).add_left (a:ℤ)

lemma directed_values {Y : ℚ[X]} {a c m : ℕ} {z : ℤ} (hm : 0 < m)
    (hy : 2 ≤ Y.natDegree) (hl : 0 < Y.leadingCoeff)
    (hv : Y.eval (c:ℚ) = a+m*z) :
    ∃ M B : ℕ, 0 < M ∧ ∀ᶠ x : ℕ in atTop, x ≡ c [MOD M] →
      ∃ y : ℕ, y ≡ a [MOD m] ∧ Y.eval (x:ℚ) = y ∧ x ≤ y ∧ y ≤ B*x^Y.natDegree := by
  obtain ⟨d,hd,Z,hn,hp,he⟩ := positive_model Y hl
  have hz : Z.eval (c:ℤ) = d*(a+m*z) := by
    apply Int.cast_injective (α := ℚ)
    rw [he,Int.cast_natCast,hv]
    push_cast
    rfl
  obtain ⟨A,B,hb⟩ := absolute_height Z (leadingCoeff_ne_zero.mp hp.ne')
  have hd' := Int.natAbs_pos.mpr hd.ne'
  refine ⟨m*d.natAbs,B,Nat.mul_pos hm hd',?_⟩
  filter_upwards [hb,eventually_positive Z hp,eventually_ge_atTop (A*d.natAbs+1)]
    with x hx hx' ht h
  obtain ⟨y,h₁,hy'⟩ := element_lift hd hz hx' h
  rw [hy',Int.natAbs_mul,Int.natAbs_natCast,hn] at hx
  refine ⟨y,h₁,?_,?_,(Nat.le_mul_of_pos_left y hd').trans hx.2⟩
  · have hh := he x
    rw [hy',Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at hh
    exact mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d:ℚ) ≠ 0) hh.symm
  have hh := (Nat.pow_le_pow_right (by omega : 0 < x) hy).trans hx.1
  rw [sq,← mul_assoc] at hh
  by_contra! hc
  exact (Nat.mul_lt_mul_of_le_of_lt (by omega : A*d.natAbs ≤ x) hc (by omega)).not_ge hh

end Steps.Lifting
