import Steps.BoxCertificate
import Steps.BoxPoly

/-! Four and six distinct nodes give the two base cases of the rank descent. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a b U X T : ℤ}

lemma nodes {n : ℕ} (h : n ≤ S.card) (hu : Set.InjOn u (S : Set ι)) :
    ∃ w : Fin n → ι, (∀ i, w i ∈ S) ∧ Function.Injective (u ∘ w) := by
  let f (i : Fin n) := S.equivFin.symm (Fin.castLE h i)
  refine ⟨fun i => (f i).val,fun i => (f i).property,fun i j hij => ?_⟩
  have he : f i = f j := Subtype.ext (hu (f i).property (f j).property hij)
  exact Fin.ext (congrArg (@Fin.val S.card) (S.equivFin.symm.injective he))

lemma flat_four (hu : Set.InjOn u (S : Set ι)) (hf : Flat 4 S u y) : S.card ≤ 3 := by
  by_contra! he
  obtain ⟨w,hw,hw'⟩ := nodes (n:=4) he hu
  exact det_vandermonde_ne_zero_iff.mpr hw' ((congrArg det (table_four u y w)).symm.trans (hf w hw))

lemma vanish {d z : ℤ} (hd : d ∣ z) (hz : |z| < d) : z = 0 := by
  by_contra he
  exact hz.not_ge (Int.le_of_dvd (abs_pos.mpr he) ((dvd_abs _ _).mpr hd))

lemma six (hu : Set.InjOn u (S : Set ι)) (hx : ∀ i ∈ S, |u i| ≤ U)
    (hb : (Nat.factorial 6:ℤ)*U^15 < b)
    (hd : ∀ w : Fin 6 → ι, (∀ i, w i ∈ S) → b ∣ (vandermonde (u ∘ w)).det) :
    S.card ≤ 5 := by
  by_contra! he
  obtain ⟨w,hw,hw'⟩ := nodes (n:=6) he hu
  apply det_vandermonde_ne_zero_iff.mpr hw'
  refine vanish (hd w hw) (lt_of_le_of_lt ?_ hb)
  have hg (i j : Fin 6) : |vandermonde (u ∘ w) i j| ≤ U^j.val := by
    change |u (w i)^j.val| ≤ _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx _ (hw i)) _
  have ht := det_columns _ _ hg
  rw [prod_pow_eq_pow_sum,show ∑ j : Fin 6, j.val = 15 by decide] at ht
  exact ht


end

end Steps.Box
