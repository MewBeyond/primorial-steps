import Steps.HeightFactors

/-! Passing from the rational lift to an integer-valued progression. -/

namespace Steps.Lifting

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors

lemma eventually_positive (Z : ℤ[X]) (hl : 0 < Z.leadingCoeff) :
    ∀ᶠ x : ℕ in atTop, 1 ≤ Z.eval (x:ℤ) := by
  induction Z using (measure (fun P : ℤ[X] => P.natDegree)).wf.induction with
  | h Z ih =>
    by_cases hh : Z.natDegree = 0
    · have he := eq_C_of_natDegree_eq_zero hh
      rw [← coeff_natDegree,hh] at hl
      exact Eventually.of_forall fun x => by rw [he,eval_C];exact hl
    have hg : Z.divX.natDegree < Z.natDegree := by
      rw [natDegree_divX_eq_natDegree_tsub_one];omega
    have he : 0 < Z.divX.leadingCoeff := by
      rwa [← coeff_natDegree,coeff_divX,natDegree_divX_eq_natDegree_tsub_one,
        Nat.sub_add_cancel (by omega),coeff_natDegree]
    simpa only [one_mul] using next_threshold Z 1 1 (by simpa only [one_mul] using ih _ hg he)

lemma positive_model (Y : ℚ[X]) (hl : 0 < Y.leadingCoeff) :
    ∃ d : ℤ, 0 < d ∧ ∃ Z : ℤ[X], Z.natDegree = Y.natDegree ∧ 0 < Z.leadingCoeff ∧
      ∀ x : ℤ, ((Z.eval x:ℤ):ℚ) = d*Y.eval (x:ℚ) := by
  obtain ⟨a,ha,A,hA⟩ := clear_poly Y
  let d := a*a
  let Z := C a*A
  have hd : 0 < d := mul_self_pos.mpr ha
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have he : Z.map (Int.castRingHom ℚ) = C (d:ℚ)*Y := by
    unfold Z d
    rw [Polynomial.map_mul,map_C,hA,Int.cast_mul,map_mul,mul_assoc]
    rfl
  have hn : (Z.map (Int.castRingHom ℚ)).natDegree = Z.natDegree :=
    natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective _
  refine ⟨d,hd,Z,by rw [← hn,he,natDegree_C_mul hd'.ne'],?_,fun x => ?_⟩
  · have h' : 0 < (Z.map (Int.castRingHom ℚ)).leadingCoeff := by
      rw [he,leadingCoeff_mul,leadingCoeff_C]
      exact mul_pos hd' hl
    rw [← coeff_natDegree,hn,coeff_map,coeff_natDegree] at h'
    exact Int.cast_pos.mp h'
  rw [← specialise,he,eval_mul,eval_C]

end Steps.Lifting
