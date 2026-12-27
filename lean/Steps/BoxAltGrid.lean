import Steps.BoxMixed
import Steps.BoxPrices
import Steps.BoxNat

/-! Applicable translated bounds when U⁵ is smaller than the modulus. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M K : ℕ}

lemma Grid.diameter (h : Grid S x t a b X T U V M) (hb : U^5 < b)
    (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
    (((x i:ℤ)-X)-((x j:ℤ)-X)).natAbs^5 < b := by
  obtain ⟨_,_,_,hi',hi'',_⟩ := h.2.2.2 i hi
  obtain ⟨_,_,_,hj',hj'',_⟩ := h.2.2.2 j hj
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) hb

lemma force_flat {ι : Type} {S : Finset ι} {u y : ι → ℤ} {n : ℕ} {U V a b X T : ℤ}
    (hn : n ≤ 8) (he : ∀ i ∈ S, equation a b X T (u i) (y i))
    (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ V)
    (hv : volume n U V < powerCols n b) : Flat n S u y := by
  intro w hw
  exact vanish (multiple (by omega) (.inl hn) he hw) ((bound hx hy hw).trans_lt hv)

theorem Grid.translated (h : Grid S x t a b X T U V M) (hc : Nat.Coprime a b)
    (hd : Charges M K) (hk : 5^b.primeFactors.card ≤ K) (hb : U^5 < b)
    (hv : Nat.factorial 8*U^12*V^4 < b^2) : S.card ≤ K*10+11 := by
  obtain ⟨u,y,hm,hu,hx,hy,he,rfl,rfl⟩ := h.cast
  have hi : IsCoprime (b:ℤ) (a:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.symm)
  refine wide (j:=3) (by omega) hi hd hk hm hu (h.diameter hb) he (by decide) ?_
  refine force_flat (n:=8) le_rfl he hx hy ?_
  rw [volumeEight,two_cols]
  exact_mod_cast hv

theorem Grid.mixed (h : Grid S x t a b X T U V M) (hc : Nat.Coprime a b)
    (hd : Charges M K) (hk : 5^b.primeFactors.card ≤ K) (hb : U^5 < b)
    (ht : ∀ i ∈ S, t i ≤ W) (hv : Nat.factorial 10*U^21*V^4*W^2 < b^4) :
    S.card ≤ K*10+11 := by
  have h₀ : Grid S x t a b X 0 U W M :=
    ⟨h.1,Nat.zero_le _,h.2.2.1,fun i hi => by
      obtain ⟨he,hx,hy,ha,hb',_⟩ := h.2.2.2 i hi
      exact ⟨he,hx,hy,ha,hb',by simpa using ht i hi,Nat.zero_le _⟩⟩
  obtain ⟨u,y,hm,hu,hx,hy,he,rfl,rfl⟩ := h₀.cast
  have hi : IsCoprime (b:ℤ) (a:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.symm)
  refine wide (j:=5) (by omega) hi hd hk hm hu (h.diameter hb) he (by decide) ?_
  refine mixed_zero (T:=(T:ℤ)) (V:=(V:ℤ)) hx ?_ hy he (by exact_mod_cast hv)
  intro i hi
  obtain ⟨_,_,_,_,_,hh,hj⟩ := h.2.2.2 i hi
  simp only [abs_le]
  omega


end

end Steps.Box
