import Steps.ShortPower

/-! A single modular sample makes the composite integral on a whole progression. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing
open Steps.Coeffs
open UniqueFactorizationMonoid

def Clears (b : ℤ) (R : ℚ[X]) : Prop :=
  ∀ x : ℤ, ∃ z : ℤ, (b:ℚ)*R.eval (x:ℚ) = z

lemma marked_input {F G : ℚ[X]} {s b x z : ℤ} {k : ℕ}
    (hs : s ≠ 0) (h₁ : (X-1)^k*F = C (s:ℚ)*(G-1))
    (h₂ : F.eval (x:ℚ) = ((s*b^k:ℤ):ℚ)*z) :
    ∃ w : ℤ, G.eval (x:ℚ) = ((1+b^k*w:ℤ):ℚ) := by
  refine ⟨(x-1)^k*z,?_⟩
  have he := congrArg (fun P : ℚ[X] => P.eval (x:ℚ)) h₁
  simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_one,eval_C,h₂,Int.cast_mul,Int.cast_pow] at he
  apply mul_left_cancel₀ (by exact_mod_cast hs : (s:ℚ) ≠ 0)
  push_cast
  linear_combination -he

lemma chain_point {G R : ℚ[X]} {b x w : ℤ} {k : ℕ} (r : ℕ)
    (hb : Clears b R) (h : G.eval (x:ℚ) = ((1+b^k*w:ℤ):ℚ)) :
    ∃ z : ℤ, (chain G R r k).eval (x:ℚ) = z := by
  have he : (1:ℤ) ≡ 1+b^k*w [ZMOD b^k] := Int.modEq_iff_dvd.mpr ⟨w,by ring⟩
  have hd := (he.pow r).dvd
  rw [one_pow] at hd
  obtain ⟨v,hv⟩ := hd
  obtain ⟨z,hz⟩ := hb (-(b^k*v))
  have h' : G.eval (x:ℚ)^r-1 = (b:ℚ)^k*v := by rw [h];exact_mod_cast hv
  refine ⟨v*z^k,?_⟩
  simp only [chain,second,eval_mul,eval_pow,eval_sub,eval_one,eval_comp]
  rw [← neg_sub (G.eval (x:ℚ)^r) 1,h']
  push_cast at hz ⊢
  rw [← hz,mul_pow]
  ring

lemma aim {Y : ℚ[X]} {c : ℕ} {z : ℤ} (hd : 2 ≤ Y.natDegree) (hz : Y.eval (c:ℚ) = z) :
    ∃ V : ℚ[X], V.natDegree = Y.natDegree ∧ 0 < V.leadingCoeff ∧
      V*(V+1) = Y*(Y+1) ∧ ∃ u : ℤ, V.eval (c:ℚ) = u := by
  have hn := leadingCoeff_ne_zero.mpr (show Y ≠ 0 by
    intro he;rw [he,natDegree_zero] at hd;omega)
  rcases lt_or_gt_of_ne hn with hl|hl
  · refine ⟨-Y-1,by rw [degree_minus,natDegree_neg],?_,by ring,-z-1,by simp [hz]⟩
    have ht : (1:ℚ[X]).natDegree < (-Y).natDegree := by rw [natDegree_one,natDegree_neg];omega
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree ht),leadingCoeff_neg]
    exact neg_pos.mpr hl
  exact ⟨Y,rfl,hl,rfl,z,hz⟩

end Steps.Tree
