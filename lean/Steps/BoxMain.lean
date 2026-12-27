import Steps.BoxWeights
import Steps.BoxMultiple
import Steps.BoxDescent

/-! Integer short boxes on the congruence x² t ≡ a (mod b). -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a b X T U V M : ℤ} {j K : ℕ}

theorem count (hc : IsCoprime b a) (hd : Charges M K)
    (h : Fits S u y M) (hu : Set.InjOn u (S : Set ι))
    (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ V)
    (he : ∀ i ∈ S, equation a b X T (u i) (y i))
    (hb : (Nat.factorial 6:ℤ)*U^15 < b)
    (hv : volume (4+(j+1)) U V < powerCols (4+(j+1)) b)
    (hj : j ≤ 5) (ht : j ≤ 3 ∨ T = 0) :
    S.card ≤ K*10+11 := by
  have hf : Flat (4+(j+1)) S u y := by
    intro w hw
    refine vanish (multiple (by omega) (by omega) he hw) ?_
    exact (bound hx hy hw).trans_lt hv
  have := descent hc hd hb h hu hx he hj hf
  omega

theorem count8 (hc : IsCoprime b a) (hd : Charges M K)
    (h : Fits S u y M) (hu : Set.InjOn u (S : Set ι))
    (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ V)
    (he : ∀ i ∈ S, equation a b X T (u i) (y i))
    (hb : (Nat.factorial 6:ℤ)*U^15 < b)
    (hv : (Nat.factorial 8:ℤ)*U^12*V^4 < b^2) :
    S.card ≤ K*10+11 := by
  refine count (j:=3) hc hd h hu hx hy he hb ?_ (by decide) (.inl le_rfl)
  rwa [show 4+(3+1) = 8 from rfl,volumeEight,two_cols]

theorem count10 (hc : IsCoprime b a) (hd : Charges M K)
    (h : Fits S u y M) (hu : Set.InjOn u (S : Set ι))
    (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ V)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hb : (Nat.factorial 6:ℤ)*U^15 < b)
    (hv : (Nat.factorial 10:ℤ)*U^21*V^6 < b^4) :
    S.card ≤ K*10+11 := by
  refine count (j:=5) hc hd h hu hx hy he hb ?_ (by decide) (.inr rfl)
  rwa [show 4+(5+1) = 10 from rfl,volumeTen,four_cols]


end

end Steps.Box
