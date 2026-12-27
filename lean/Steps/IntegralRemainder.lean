import Steps.LiftProgression

/-! Clearing the residual factor introduces only a fixed multiplier in divisibility. -/

namespace Steps.Lifting

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors
open UniqueFactorizationMonoid EuclideanDomain

noncomputable abbrev overQ (F : ℤ[X]) := F.map (Int.castRingHom ℚ)

lemma degree_overQ (F : ℤ[X]) : (overQ F).natDegree = F.natDegree :=
  natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective _

lemma residual_model {G : ℚ[X]} (hd : 2 ≤ (radical G).natDegree) :
    ∃ W : ℤ[X], 2 ≤ W.natDegree ∧ W.natDegree = (radical G).natDegree ∧ Reduced W ∧
      ∃ D : ℕ, 0 < D ∧ ∀ x : ℤ, ∃ b : ℤ,
        (D:ℚ)*G.eval (x:ℚ) = ((W.eval x:ℤ):ℚ)*b := by
  obtain ⟨d,hd',W,hw⟩ := clear_poly (radical G)
  have hd'' : (d:ℚ) ≠ 0 := by exact_mod_cast hd'
  have he : W.natDegree = (radical G).natDegree := by
    rw [← degree_overQ,overQ,hw,natDegree_C_mul hd'']
  obtain ⟨e,he',hh⟩ := denominators (divRadical G)
  refine ⟨W,hd.trans_eq he.symm,he,?_,((d*e)^2).toNat,?_,fun x => ?_⟩
  · unfold Reduced
    rw [hw]
    have h := (isUnit_iff_ne_zero.mpr hd'').map (C : ℚ →+* ℚ[X])
    obtain ⟨u,hu⟩ := (show C (d:ℚ) ∣ (1:ℚ[X]) from h.dvd)
    exact ((separable_C _).mpr (isUnit_iff_ne_zero.mpr hd'')).mul
      (PerfectField.separable_iff_squarefree.mpr squarefree_radical) ⟨u,0,by rw [zero_mul,add_zero,mul_comm,← hu]⟩
  · have h := sq_pos_of_ne_zero (mul_ne_zero hd' he')
    omega
  obtain ⟨b,hb⟩ := hh x
  refine ⟨d*e*b,?_⟩
  have h₁ := congrArg (fun P : ℚ[X] => P.eval (x:ℚ)) (radical_mul_divRadical (a := G))
  simp only [eval_mul] at h₁
  rw [← specialise,hw,eval_mul,eval_C,Int.cast_mul,Int.cast_mul,← hb,← h₁,
    ← Int.cast_natCast,Int.toNat_of_nonneg (sq_nonneg _),Int.cast_pow,Int.cast_mul]
  ring

end Steps.Lifting
