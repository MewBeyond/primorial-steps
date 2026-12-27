import Steps.CurveDifferences

/-! Polynomial graphs of degree one and two require different residue labels. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a X Z A C T : ℤ}
  {m b K N U J Q : ℕ} {p q : ℕ → ℤ}

lemma linear_lift (a X T D : ℤ) (p : ℕ → ℤ) (hp : p 3 = 0) (hv : p 2 = 0) :
    ∃ g, ∀ x, valAt 4 g x = (X+x)^2*(D*T-valAt 4 p x)-D*a := by
  let w := D*T-p 0
  let v : Fin 4 → ℤ := ![X^2*w-D*a,2*X*w-X^2*p 1,w-2*X*p 1,-p 1]
  let g (i : ℕ) := if h : i < 4 then v ⟨i,h⟩ else 0
  refine ⟨g,fun x => ?_⟩
  norm_num [valAt,sum_range_succ,w,g,v,hp,hv]
  ring

lemma linear_count (hb : 0 < b) (hc : IsCoprime (b:ℤ) a)
    (hu : Set.InjOn u (S : Set ι)) (hg : ∀ i ∈ S, ∀ l ∈ S, u i ≠ u l → ¬ b ∣ (u i-u l).natAbs^3)
    (he : ∀ i ∈ S, equation a b X T (u i) (y i)) (hr : Relation S u y 0 p q)
    (hq : q 0 ≠ 0) (hp : p 3 = 0) (hv : p 2 = 0) : S.card ≤ 3^b.primeFactors.card := by
  obtain ⟨g,hv⟩ := linear_lift a X T (q 0) p hp hv
  have hz : valAt 4 g (-X) = -(q 0)*a := by rw [hv]; ring
  refine separate_count (n:=3) (by decide) hb hc hq hz ?_ hu hg
  intro i hi
  have hl := hr _ hi
  rw [val_one] at hl
  have hd := mul_dvd_mul_left (q 0) (he _ hi : (b:ℤ) ∣ _)
  rw [hv,show valAt 4 p (u i) = -y i*q 0 by linarith]
  exact hd.trans (dvd_of_eq (by ring))

lemma exact_lift (a X T D : ℤ) (p : ℕ → ℤ) (hp : p 3 = 0) :
    ∃ g, g 4 = -p 2 ∧ ∀ x, valAt 5 g x = (X+x)^2*(D*T-valAt 4 p x)-D*a := by
  let w := D*T-p 0
  let v : Fin 5 → ℤ := ![X^2*w-D*a,2*X*w-X^2*p 1,w-2*X*p 1-X^2*p 2,
    -p 1-2*X*p 2,-p 2]
  let g (i : ℕ) := if h : i < 5 then v ⟨i,h⟩ else 0
  refine ⟨g,by simp [g,v],fun x => ?_⟩
  norm_num [valAt,sum_range_succ,w,g,v,hp]
  ring


lemma fourth_label (hb : 0 < K)
    (hu : Set.InjOn u (S : Set ι)) (hg : ∀ i ∈ S, ∀ l ∈ S, (u i-u l).natAbs ≤ U)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i)) (hr : Relation S u y 0 p q)
    (hp : p 3 = 0) (hw : U^4 < K)
    (hk : ∀ v : ℤ, q 0*(b:ℤ) ∣ v*(-p 2) → (K:ℤ) ∣ v) :
    S.card ≤ 4^K.primeFactors.card := by
  obtain ⟨g,ht,hv⟩ := exact_lift a X 0 (q 0) p hp
  refine top_labels (n:=4) (D:=q 0*(b:ℤ)) (f:=g) (by decide) hb
    (by rw [show g 4 = -p 2 from ht];exact hk) ?_ hu ?_
  · intro i hi
    have hl := hr _ hi
    rw [val_one] at hl
    have hd := mul_dvd_mul_left (q 0) (he _ hi : (b:ℤ) ∣ _)
    rw [hv,show valAt 4 p (u i) = -y i*q 0 by linarith]
    exact hd.trans (dvd_of_eq (by ring))
  intro i hi j hj hne hd
  exact hw.not_ge ((Nat.le_of_dvd (Nat.pow_pos (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)))
    hd).trans (Nat.pow_le_pow_left (hg _ hi _ hj) _))

end

end Steps.Curve
