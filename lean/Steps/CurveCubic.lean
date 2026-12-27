import Steps.CurveThin

/-! If the graph has exact degree three the narrow matrix already has full rank. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {n : ℕ} {a X T M : ℤ}
  {b K j : ℕ} {p q : ℕ → ℤ}

def cubic (p : ℕ → ℤ) (D : ℤ) (i j : ℕ) :=
  if j < 3 then (if i = j then D else 0)
  else (if i = j-3 then -p 0 else 0) + (if i = j-2 then -p 1 else 0) +
    (if i = j-1 then -p 2 else 0) + (if i = j then -p 3 else 0)

def transform (n : ℕ) (p : ℕ → ℤ) (D : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => cubic p D i.val j.val

lemma det_cubic (n : ℕ) (hp : p 3 ≠ 0) {D : ℤ} (hD : D ≠ 0) :
    (transform n p D).det ≠ 0 := by
  have ht : (transform n p D).BlockTriangular id := by
    intro i j hij
    change j.val < i.val at hij
    simp [transform,cubic,show i.val ≠ j.val by omega,show i.val ≠ j.val-1 by omega,
      show i.val ≠ j.val-2 by omega,show i.val ≠ j.val-3 by omega]
  rw [det_of_upperTriangular ht]
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  by_cases hi : i.val < 3
  · simp [transform,cubic,hi,hD]
  simp [transform,cubic,hi,hp,show i.val ≠ i.val-1 by omega,
    show i.val ≠ i.val-2 by omega,show i.val ≠ i.val-3 by omega]

lemma run_cubic (x t D : ℤ) (h : valAt 4 p x + t*D = 0) (hj : j < n) :
    ∑ i ∈ range n, x^i*cubic p D i j = D*thin x t j := by
  by_cases ht : j < 3
  · simp [cubic,ht,mul_ite,hj,thin,mul_comm]
  simp [cubic,ht,thin,mul_ite,hj,mul_add,sum_add_distrib,
    show j-1<n by omega,show j-2<n by omega,show j-3<n by omega]
  generalize he : j-3 = z
  rw [show j-2 = z+1 by omega,show j-1 = z+2 by omega,show j = z+3 by omega,
    pow_add,pow_add,pow_add]
  norm_num [valAt,sum_range_succ] at h
  linear_combination -x^z*h

lemma rule_cubic (hu : Set.InjOn u (S : Set ι)) (hf : ThinFlat n S u y)
    (hr : Relation S u y 0 p q) (hq : q 0 ≠ 0) (hp : p 3 ≠ 0) :
    S.card < n := by
  by_contra! hh
  obtain ⟨w,hw,hi⟩ := nodes hh hu
  have he : vandermonde (u ∘ w) * transform n p (q 0) = q 0 • narrow u y w := by
    ext i j
    have hl := hr _ (hw i)
    rw [val_one] at hl
    simp only [mul_apply,vandermonde_apply,Function.comp_apply,transform,of_apply,
      smul_apply,smul_eq_mul,narrow]
    rw [Fin.sum_univ_eq_sum_range (fun l => u (w i)^l*cubic p (q 0) l j.val)]
    exact run_cubic _ _ _ hl j.isLt
  have hh' := congrArg Matrix.det he
  rw [det_mul,det_smul,hf w hw,mul_zero] at hh'
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hi) (det_cubic _ hp hq) hh'

theorem count_narrow (hb : 0 < b) (hc : IsCoprime (b:ℤ) a)
    (hd : Charges M K) (hk : 4^b.primeFactors.card ≤ K)
    (h : Fits S u y M) (hu : Set.InjOn u (S : Set ι))
    (hg : ∀ i ∈ S, ∀ l ∈ S, u i ≠ u l → ¬ b ∣ (u i-u l).natAbs^4)
    (he : ∀ i ∈ S, equation a b X T (u i) (y i))
    (hj : j ≤ 5) (hf : ThinFlat (4+j) S u y) : S.card ≤ K*10+11 := by
  refine (descend (j:=j) hd ?_ h hu hj (widen (n:=4+j) (by omega) hf)).trans (by omega)
  intro R hR hu' p q hr hq
  by_cases hp : p 3 = 0
  · have := (quadratic_count hb hc hu' (fun i hi l hl => hg i (hR hi) l (hR hl))
      (fun i hi => he i (hR hi)) hr hq hp).trans hk
    omega
  have hf' : ThinFlat (4+j) R u y := fun w hw => hf w (fun i => hR (hw i))
  have := rule_cubic hu' hf' hr hq hp
  have : 0 < K := lt_of_lt_of_le (Nat.pow_pos (by decide)) hk
  omega

end

end Steps.Curve
