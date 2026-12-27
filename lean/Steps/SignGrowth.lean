import Steps.NormalGain

/-! Polynomial size facts over the integers, without analytic inputs. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial
open Filter

lemma horner (F : ℤ[X]) (x : ℕ) :
    F.eval (x:ℤ) = x * F.divX.eval (x:ℤ) + F.coeff 0 := by
  simpa using congrArg (fun p : ℤ[X] => p.eval (x:ℤ)) (X_mul_divX_add F).symm

lemma higher {F : ℤ[X]} (h : 0 < F.natDegree) : F.divX ≠ 0 := by
  intro ht
  have hh := congrArg natDegree (divX_eq_zero_iff.mp ht)
  rw [natDegree_C] at hh
  omega

lemma next_threshold (F : ℤ[X]) (s u : ℤ)
    (h : ∀ᶠ x : ℕ in atTop, 1 ≤ s*F.divX.eval (x:ℤ)) :
    ∀ᶠ x : ℕ in atTop, u ≤ s*F.eval (x:ℤ) := by
  filter_upwards [h,eventually_ge_atTop (u-s*F.coeff 0).toNat] with x hx ht
  rw [horner]
  have he : u-s*F.coeff 0 ≤ (x:ℤ) := by omega
  nlinarith only [he,mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg x)]

lemma sign_stable (F : ℤ[X]) (h : F ≠ 0) :
    ∃ s : ℤ, ∀ᶠ x : ℕ in atTop, 1 ≤ s*F.eval (x:ℤ) := by
  induction F using (measure (fun p : ℤ[X] => p.natDegree)).wf.induction with
  | h F ih =>
    by_cases hh : F.natDegree = 0
    · have he := eq_C_of_natDegree_eq_zero hh
      have hn : F.coeff 0 ≠ 0 := by
        intro hn
        rw [hn,map_zero] at he
        exact h he
      rcases lt_or_gt_of_ne hn with hm|hm
      · refine ⟨-1,Eventually.of_forall fun x => ?_⟩
        rw [he,eval_C];omega
      refine ⟨1,Eventually.of_forall fun x => ?_⟩
      rw [he,eval_C];omega
    have hl : F.divX.natDegree < F.natDegree := by
      rw [natDegree_divX_eq_natDegree_tsub_one];omega
    obtain ⟨s,hs⟩ := ih F.divX hl (higher (by omega))
    exact ⟨s,next_threshold F s 1 hs⟩

lemma dominates {F : ℤ[X]} (h : 2 ≤ F.natDegree) :
    ∃ s : ℤ, ∀ u : ℤ, ∀ᶠ x : ℕ in atTop, u*x ≤ s*F.eval (x:ℤ) := by
  have h' : 0 < F.divX.natDegree := by rw [natDegree_divX_eq_natDegree_tsub_one];omega
  obtain ⟨s,hs⟩ := sign_stable _ (higher h')
  refine ⟨s,fun u => ?_⟩
  filter_upwards [next_threshold F.divX s (u+1) hs,
    eventually_ge_atTop (-(s*F.coeff 0)).toNat] with x hx ht
  have he : -(s*F.coeff 0) ≤ (x:ℤ) := by omega
  rw [horner]
  nlinarith only [he,mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg x)]

end Steps.Grid
