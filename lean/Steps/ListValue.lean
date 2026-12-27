import Steps.ListPoly

/-! Modular evaluation of the coefficient lists. -/

namespace Steps.Coeffs

open Nat Polynomial
open scoped Classical

noncomputable def raw (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::u => a+x*raw x u

noncomputable def residue (x m : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::u => (a+x*residue x m u)%m

lemma evaluated (x : ℤ) (u : List ℤ) : (poly u).eval (x:ℚ) = (raw x u:ℚ) := by
  induction u with
  | nil => simp [poly,raw]
  | cons a u ih => simp only [poly,raw,eval_add,eval_mul,eval_C,eval_X,ih,Int.cast_add,Int.cast_mul]

lemma congruent {x y m : ℤ} (h : x ≡ y [ZMOD m]) (u : List ℤ) :
    raw x u ≡ raw y u [ZMOD m] := by
  induction u with
  | nil => rfl
  | cons a u ih => exact Int.ModEq.add_left _ (h.mul ih)

lemma correct (x m : ℤ) (u : List ℤ) : residue x m u ≡ raw x u [ZMOD m] := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [raw,residue]
    exact (Int.mod_modEq ..).trans ((ih.mul_left x).add_left a)

noncomputable def lift (u : List ℤ) (D : ℤ) : ℚ[X] := C (D:ℚ)⁻¹*poly u

lemma witness {u f : List ℤ} {D w A : ℤ} {c : ℕ} (hd : D ≠ 0)
    (hu : residue c (D*A) u = D*w) (hf : residue w A f = 0) :
    ∃ x z : ℤ, (lift u D).eval (c:ℚ) = x ∧ (poly f).eval (x:ℚ) = (A:ℚ)*z := by
  have h₁ := correct c (D*A) u
  rw [hu] at h₁
  obtain ⟨z,hz⟩ := h₁.dvd
  let x := w+A*z
  have h₂ : raw c u = D*x := by unfold x;linear_combination hz
  have h₃ : w ≡ x [ZMOD A] := Int.modEq_iff_dvd.mpr ⟨z,by unfold x;ring⟩
  have h₄ := (correct w A f).trans (congruent h₃ f)
  rw [hf] at h₄
  obtain ⟨b,hb⟩ := h₄.dvd
  rw [sub_zero] at hb
  refine ⟨x,b,?_,by rw [evaluated,hb,Int.cast_mul]⟩
  have he : (poly u).eval (c:ℚ) = ((raw c u:ℤ):ℚ) := by simpa using evaluated (c:ℤ) u
  rw [lift,eval_mul,eval_C,he,h₂,Int.cast_mul,inv_mul_cancel_left₀ (by exact_mod_cast hd)]

noncomputable def minusOne : ℕ → List ℤ
  | 0 => [0]
  | n+1 => -1::(List.replicate n 0 ++ [1])

lemma shifted (n : ℕ) : poly (List.replicate n 0 ++ [1]) = X^n := by
  induction n with
  | zero => simp [single]
  | succ n ih => rw [List.replicate_succ,List.cons_append,poly,Int.cast_zero,map_zero,zero_add,
      ih,pow_succ,mul_comm]

lemma shift (n : ℕ) : poly (minusOne n) = X^n-1 := by
  cases n with
  | zero => simp [minusOne,single]
  | succ n =>
    rw [minusOne,poly,shifted,pow_succ]
    simp only [Int.cast_neg,Int.cast_one,map_neg,map_one]
    ring

end Steps.Coeffs
