import Steps.SignChain

/-! Specialize the rational identity, retaining a fixed denominator. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting

def pair (n : ℕ) := n*(n+1)

lemma rational_pair {Y A W : ℚ[X]} {k : ℕ} (ha : A ≠ 0) (hw : W.Separable)
    (h : A^k*W ∣ Y*(Y+1)) :
    ∃ T F : ℤ[X], T.natDegree = A.natDegree ∧ T ≠ 0 ∧ F.natDegree = W.natDegree ∧
    Reduced F ∧ ∃ M : ℕ, 0 < M ∧ ∀ t x : ℕ, Y.eval (t:ℚ) = x →
      absolute T t ^ k * absolute F t ∣ M*pair x := by
  obtain ⟨B,hb⟩ := h
  obtain ⟨d,hd,T,ht⟩ := clear_poly A
  obtain ⟨e,he,F,hf⟩ := clear_poly W
  obtain ⟨b,hb',hh⟩ := denominators B
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have he' : (e:ℚ) ≠ 0 := by exact_mod_cast he
  have ht' : overQ T = C (d:ℚ)*A := ht
  have hf' : overQ F = C (e:ℚ)*W := hf
  let L := d^k*e*b
  refine ⟨T,F,?_,?_,?_,?_,L.natAbs,Int.natAbs_pos.mpr (by unfold L;positivity),fun t x hx => ?_⟩
  · rw [← degree_overQ,ht',natDegree_C_mul hd']
  · intro hz
    rw [hz,overQ,Polynomial.map_zero] at ht'
    exact mul_ne_zero (C_ne_zero.mpr hd') ha ht'.symm
  · rw [← degree_overQ,hf',natDegree_C_mul he']
  · unfold Reduced
    rw [hf]
    exact ((separable_C _).mpr (isUnit_iff_ne_zero.mpr he')).mul hw (unit_constant W he')
  obtain ⟨z,hz⟩ := hh t
  rw [Int.cast_natCast] at hz
  have hg := congrArg (fun P : ℚ[X] => P.eval (t:ℚ)) hb
  simp only [eval_mul,eval_pow,eval_add,eval_one,hx] at hg
  have hi : L*(pair x:ℤ) = (T.eval (t:ℤ))^k*F.eval (t:ℤ)*z := by
    apply Int.cast_injective (α := ℚ)
    unfold L pair
    push_cast
    rw [← ev,← ev,ht',hf',eval_mul,eval_mul,eval_C,eval_C,hg,← hz]
    ring
  have hj := congrArg Int.natAbs hi
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hj
  exact ⟨z.natAbs,hj⟩

end Steps.Tree
