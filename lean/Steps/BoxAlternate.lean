import Steps.BoxResidues
import Steps.BoxDescent

/-! For wider intervals replace the six-node obstruction by the local residue bound. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a X T M : ℤ}
  {b K j : ℕ} {p q : ℕ → ℤ}

lemma lift_list (a X T D : ℤ) (p : ℕ → ℤ) :
    ∃ g, ∀ x, valAt 6 g x = (X+x)^2*(D*T-valAt 4 p x)-D*a := by
  obtain ⟨v,hv⟩ := lift_poly a X T D p
  let g (i : ℕ) := if h : i < 6 then v ⟨i,h⟩ else 0
  refine ⟨g,fun x => ?_⟩
  rw [← hv,valAt,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun i _ => by simp [g])

lemma poly_alt (hb : 0 < b) (hc : IsCoprime (b:ℤ) a)
    (hu : Set.InjOn u (S : Set ι)) (hg : ∀ i ∈ S, ∀ l ∈ S, u i ≠ u l → ¬ b ∣ (u i-u l).natAbs^5)
    (he : ∀ i ∈ S, equation a b X T (u i) (y i)) (hr : Relation S u y 0 p q)
    (hq : q 0 ≠ 0) : S.card ≤ 5^b.primeFactors.card := by
  obtain ⟨g,hv⟩ := lift_list a X T (q 0) p
  have hz : valAt 6 g (-X) = -(q 0)*a := by rw [hv]; ring
  refine separate_count (n:=5) (by decide) hb hc hq hz ?_ hu hg
  intro i hi
  have hl := hr _ hi
  rw [val_one] at hl
  have hd := mul_dvd_mul_left (q 0) (he _ hi : (b:ℤ) ∣ _)
  rw [hv,show valAt 4 p (u i) = -y i*q 0 by linarith]
  exact hd.trans (dvd_of_eq (by ring))

theorem separated_flat (hb : 0 < b) (hc : IsCoprime (b:ℤ) a)
    (hd : Charges M K) (hk : 5^b.primeFactors.card ≤ K)
    (h : Fits S u y M) (hu : Set.InjOn u (S : Set ι))
    (hg : ∀ i ∈ S, ∀ l ∈ S, u i ≠ u l → ¬ b ∣ (u i-u l).natAbs^5)
    (he : ∀ i ∈ S, equation a b X T (u i) (y i))
    (hj : j ≤ 5) (hf : Flat (4+(j+1)) S u y) : S.card ≤ K*10+11 := by
  refine (descend hd ?_ h hu hj hf).trans (by omega)
  intro R hR hu' p q hr hq
  have := (poly_alt hb hc hu' (fun i hi l hl => hg i (hR hi) l (hR hl))
    (fun i hi => he i (hR hi)) hr hq).trans hk
  omega

theorem wide (hb : 0 < b) (hc : IsCoprime (b:ℤ) a)
    (hd : Charges M K) (hk : 5^b.primeFactors.card ≤ K)
    (h : Fits S u y M) (hu : Set.InjOn u (S : Set ι))
    (hg : ∀ i ∈ S, ∀ l ∈ S, (u i-u l).natAbs^5 < b)
    (he : ∀ i ∈ S, equation a b X T (u i) (y i))
    (hj : j ≤ 5) (hf : Flat (4+(j+1)) S u y) : S.card ≤ K*10+11 := by
  refine separated_flat hb hc hd hk h hu ?_ he hj hf
  intro i hi l hl hv hg'
  exact (hg _ hi _ hl).not_ge (Nat.le_of_dvd (Nat.pow_pos (Int.natAbs_pos.mpr
    (sub_ne_zero.mpr hv))) hg')

end

end Steps.Box
