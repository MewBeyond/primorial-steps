import Steps.GoodReduction
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Perfect
import Steps.ClearBezout

/-! Use one algebraic generator for two distinct roots and their inverse difference. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid
open IntermediateField

lemma generator (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] :
    ∃ a : L, ∀ x : L, ∃ P : ℚ[X], aeval a P = x := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element ℚ L
  refine ⟨a,fun x => ?_⟩
  have ht : x ∈ (ℚ⟮a⟯).toSubalgebra := by
    change x ∈ ℚ⟮a⟯
    rw [ha]
    exact mem_top
  rw [adjoin_simple_toSubalgebra_of_integral (IsIntegral.of_finite ℚ a),
    Algebra.adjoin_singleton_eq_range_aeval] at ht
  exact ht

lemma branches {F : ℤ[X]} (hd : 2 ≤ F.natDegree) (hf : Reduced F) :
    ∃ H U V W : ℚ[X], 0 < H.natDegree ∧
      H ∣ (F.map (Int.castRingHom ℚ)).comp U ∧
      H ∣ (F.map (Int.castRingHom ℚ)).comp V ∧ H ∣ W*(U-V)-1 := by
  let P := F.map (Int.castRingHom ℚ)
  let L := P.SplittingField
  have hs : P.Separable := hf
  have he : P.natDegree = F.natDegree :=
    natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective _
  haveI : Nontrivial (P.rootSet L) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [card_rootSet_eq_natDegree hs (SplittingField.splits P),he];exact hd)
  obtain ⟨u,v,hne⟩ := exists_pair_ne (P.rootSet L)
  have hu := (mem_rootSet.mp u.property).2
  have hv := (mem_rootSet.mp v.property).2
  obtain ⟨a,ha⟩ := generator L
  obtain ⟨U,hU⟩ := ha u
  obtain ⟨V,hV⟩ := ha v
  obtain ⟨W,hW⟩ := ha ((u:L)-v)⁻¹
  refine ⟨minpoly ℚ a,U,V,W,minpoly.natDegree_pos (IsIntegral.of_finite ℚ a),
    minpoly.dvd ℚ a ?_,minpoly.dvd ℚ a ?_,minpoly.dvd ℚ a ?_⟩
  · rw [aeval_comp,hU]
    exact hu
  · rw [aeval_comp,hV]
    exact hv
  rw [map_sub,map_mul,map_sub,hW,hU,hV,map_one,
    inv_mul_cancel₀ (sub_ne_zero.mpr (fun h => hne (Subtype.ext h))),sub_self]

end Steps.Factors
