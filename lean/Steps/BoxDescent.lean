import Steps.BoxVander

/-! A vanishing prefix of at most ten columns gives a uniform divisor bound. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a b U X T M : ℤ} {K j : ℕ}

lemma pivot {n : ℕ} (h : ¬ Flat n S u y) :
    ∃ w : Fin n → ι, (∀ i, w i ∈ S) ∧ (table u y w).det ≠ 0 := by
  unfold Flat at h
  push_neg at h
  exact h

theorem descend (hd : Charges M K)
    (base : ∀ R : Finset ι, R ⊆ S → Set.InjOn u (R : Set ι) → ∀ p q,
      Relation R u y 0 p q → q 0 ≠ 0 → R.card ≤ K*10+6)
    (h : Fits S u y M) (hu : Set.InjOn u (S : Set ι))
    (hj : j ≤ 5) (hf : Flat (4+(j+1)) S u y) : S.card ≤ K*10+6+j := by
  induction j generalizing S with
  | zero =>
    by_cases ht : Flat 4 S u y
    · have := flat_four hu ht
      omega
    obtain ⟨w,hw,hw'⟩ := pivot ht
    obtain ⟨p,q,hr,_,hl⟩ := recover h hj hf hw
    have := base _ (Subset.refl _) hu p q hr (hl.trans_ne hw')
    omega
  | succ j ih =>
    by_cases ht : Flat (4+(j+1)) S u y
    · have := ih base h hu (by omega) ht
      omega
    obtain ⟨w,hw,hw'⟩ := pivot ht
    obtain ⟨p,q,hr,hs,hl⟩ := recover h hj hf hw
    by_cases hv : ∀ z ∈ S, valAt (j+2) q (u z) ≠ 0
    · have := count_divisors h hj hd hu hr hs (hl.trans_ne hw') hw hl hv
      omega
    push_neg at hv
    obtain ⟨z,hz,hv⟩ := hv
    have hsub : S.erase z ⊆ S := erase_subset _ _
    have hg := ih (fun R hR => base R (Subset.trans hR hsub)) ⟨h.1,fun i hi => h.2 i (hsub hi)⟩
      (hu.mono (show (↑(S.erase z) : Set ι) ⊆ ↑S from hsub))
      (by omega)
      (hr.drop hu (hl.trans_ne hw') hz hv)
    rw [card_erase_of_mem hz] at hg
    omega

theorem descent (hc : IsCoprime b a) (hd : Charges M K)
    (hb : (Nat.factorial 6:ℤ)*U^15 < b)
    (h : Fits S u y M) (hu : Set.InjOn u (S : Set ι))
    (hx : ∀ i ∈ S, |u i| ≤ U) (he : ∀ i ∈ S, equation a b X T (u i) (y i))
    (hj : j ≤ 5) (hf : Flat (4+(j+1)) S u y) : S.card ≤ K*10+6+j := by
  refine descend hd ?_ h hu hj hf
  intro R hR hu' p q hr hq
  have := six hu' (fun i hi => hx i (hR hi)) hb (fun _ hw =>
    polynomial_modulus hc (fun i hi => he i (hR hi)) hr hq hw)
  omega

end

end Steps.Box
