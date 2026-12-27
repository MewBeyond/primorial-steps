import Steps.BoxAlternate

/-! A minor with three pure columns can be extended by the missing cubic. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {n : ℕ} {a X T M : ℤ}
  {b K j : ℕ} {p q : ℕ → ℤ}

def thin (x t : ℤ) (k : ℕ) := if k < 3 then x^k else t*x^(k-3)

def narrow (u y : ι → ℤ) (w : Fin n → ι) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => thin (u (w i)) (y (w i)) j.val

def ThinFlat (n : ℕ) (S : Finset ι) (u y : ι → ℤ) :=
  ∀ w : Fin n → ι, (∀ i, w i ∈ S) → (narrow u y w).det = 0

lemma widen (hn : 3 ≤ n) (hf : ThinFlat n S u y) : Flat (n+1) S u y := by
  intro w hw
  let c : Fin (n+1) := ⟨3,by omega⟩
  rw [det_succ_column _ c]
  refine sum_eq_zero fun i _ => ?_
  have he : (table u y w).submatrix i.succAbove c.succAbove =
      narrow u y (w ∘ i.succAbove) := by
    ext l k
    simp only [submatrix_apply,table,narrow,of_apply,Function.comp_apply,entry,thin]
    by_cases hk : k.val < 3
    · rw [Fin.succAbove_of_castSucc_lt c k (show k.val < 3 from hk)]
      simp [hk,show k.val < 4 by omega]
    · rw [Fin.succAbove_of_le_castSucc c k (show 3 ≤ k.val by omega)]
      simp [hk,show ¬k.val+1 < 4 by omega,show k.val+1-4 = k.val-3 by omega]
  rw [he,hf (w ∘ i.succAbove) (fun l => hw (i.succAbove l)),mul_zero]

lemma quadratic_lift (a X T D : ℤ) (p : ℕ → ℤ) (hp : p 3 = 0) :
    ∃ g, ∀ x, valAt 5 g x = (X+x)^2*(D*T-valAt 4 p x)-D*a := by
  let w := D*T-p 0
  let v : Fin 5 → ℤ := ![X^2*w-D*a,2*X*w-X^2*p 1,w-2*X*p 1-X^2*p 2,
    -p 1-2*X*p 2,-p 2]
  let g (i : ℕ) := if h : i < 5 then v ⟨i,h⟩ else 0
  refine ⟨g,fun x => ?_⟩
  norm_num [valAt,sum_range_succ,w,g,v,hp]
  ring

lemma quadratic_count (hb : 0 < b) (hc : IsCoprime (b:ℤ) a)
    (hu : Set.InjOn u (S : Set ι)) (hg : ∀ i ∈ S, ∀ l ∈ S, u i ≠ u l → ¬ b ∣ (u i-u l).natAbs^4)
    (he : ∀ i ∈ S, equation a b X T (u i) (y i)) (hr : Relation S u y 0 p q)
    (hq : q 0 ≠ 0) (hp : p 3 = 0) : S.card ≤ 4^b.primeFactors.card := by
  obtain ⟨g,hv⟩ := quadratic_lift a X T (q 0) p hp
  have hz : valAt 5 g (-X) = -(q 0)*a := by rw [hv]; ring
  refine separate_count (n:=4) (by decide) hb hc hq hz ?_ hu hg
  intro i hi
  have hl := hr _ hi
  rw [val_one] at hl
  have hd := mul_dvd_mul_left (q 0) (he _ hi : (b:ℤ) ∣ _)
  rw [hv,show valAt 4 p (u i) = -y i*q 0 by linarith]
  exact hd.trans (dvd_of_eq (by ring))

end

end Steps.Curve
