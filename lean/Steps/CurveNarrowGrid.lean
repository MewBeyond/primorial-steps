import Steps.CurveFrames
import Steps.CurveTranslated
import Steps.CurveTangent

/-! Abscissa windows with a general auxiliary curve and either narrow fine test. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M Q N m P L D J : ℕ}
  {A C : ℤ} {F : Frame}

def Ready (F : Frame) (M Q N : ℕ) :=
  F.size ≤ M ∧ 1 ≤ N ∧ F.count ≤ 21*N ∧ 1 ≤ Q ∧ SupplyAt F.price Q N M

lemma grid_span (h : Grid S x t a b X 0 U W M) (i : ℕ) (hi : i ∈ S)
    (l : ℕ) (hl : l ∈ S) : (((x i:ℤ)-X)-((x l:ℤ)-X)).natAbs ≤ U := by
  obtain ⟨_,_,_,h₃,h₄,_⟩ := h.2.2.2 _ hi
  obtain ⟨_,_,_,h₅,h₆,_⟩ := h.2.2.2 _ hl
  omega

lemma grid_coprime (hc : a.Coprime b) : IsCoprime (b:ℤ) (a:ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.symm)

theorem narrow_grid (h : Grid S x t a b X 0 U V M) (hc : a.Coprime b)
    (hr : Ready F M Q N) (ht : b ≤ M) (hb : 0 < b)
    (hd : Charges M N) (hk : 4^b.primeFactors.card ≤ N)
    (h₀ : U^4 < b*Q^4) (h₁ : F.size.factorial*U^F.totalU*V^F.totalV < b^F.saved)
    (h₂ : Nat.factorial 8*U^13*V^5 < b^3*Q^28) :
    S.card ≤ 21*(N^4*Q) := by
  obtain ⟨u,y,hf,hu,hx,hy,he,rfl,rfl⟩ := h.cast
  obtain ⟨hm,hn,hc₀,hq,hs⟩ := hr
  simp only [Nat.cast_zero] at he hf hy
  refine count_frame (u:=fun i => (x i:ℤ)-X) (y:=fun i => (t i:ℤ)-0)
    (F:=F) (b:=(b:ℤ)) ?_ hs (by exact_mod_cast hm)
    (by omega) (by simpa using ht) hn hc₀ hq hu hf (raw_drop hx hy he (by exact_mod_cast h₁))
  refine thin_slice (j:=4) (e:=27) (c:=3) (by decide) (by decide) (three_thin _)
    hb (grid_coprime hc) hd hk hf hu (grid_span h) h₀ he ?_
  rw [show 4+4 = (8:ℕ) by decide,show 27+1=(28:ℕ) by decide]
  intro w hw
  have hh := thin_bound (n:=8) (u:=fun i => (x i:ℤ)-X) (y:=fun i => (t i:ℤ)-0) (U:=(U:ℤ))
    (V:=(V:ℤ)) (w:=w) hx hy hw
  rw [thinVolEight] at hh
  have h₂' : (Nat.factorial 8:ℤ)*(U:ℤ)^13*(V:ℤ)^5 < (b:ℤ)^3*(Q:ℤ)^28 :=
    by exact_mod_cast h₂
  refine lt_of_le_of_lt ?_ h₂'
  exact hh

theorem six_grid (h : Grid S x t a b X 0 U W M) (hc : a.Coprime b)
    (hr : Ready F M Q N) (ht : b ≤ M) (hb : 0 < b)
    (hd : Charges M N) (hk : 4^b.primeFactors.card ≤ N) (hD : 0 < D)
    (hy : ∀ i ∈ S, t i ≤ T+V ∧ T ≤ t i+V)
    (hj : ∀ i ∈ S, |(D:ℤ)*(t i-T:ℤ)+A*(x i-X:ℤ)+C| ≤ (J:ℤ))
    (h₀ : U^4 < b*Q^4)
    (h₁ : F.size.factorial*U^F.totalU*V^F.saved*W^(F.totalV-F.saved) < b^F.saved)
    (h₂ : Nat.factorial 6*U^6*J^2*V < b*Q^15*D^2) :
    S.card ≤ 21*(N^4*Q) := by
  obtain ⟨u,y,hf,hu,hx,hw,he,rfl,rfl⟩ := h.cast
  obtain ⟨hm,hn,hc₀,hq,hs⟩ := hr
  simp only [Nat.cast_zero] at he hf hw
  have ht' (i) (h' : i ∈ S) : |(t i:ℤ)-0-T| ≤ (V:ℤ) := by
    have := hy _ h'
    rw [abs_le]
    omega
  refine count_frame (u:=fun i => (x i:ℤ)-X) (y:=fun i => (t i:ℤ)-0)
    (F:=F) (b:=(b:ℤ)) ?_ hs (by exact_mod_cast hm)
    (by omega) (by simpa using ht) hn hc₀ hq hu hf
      (frame_drop hx ht' hw he (by exact_mod_cast h₁))
  refine thin_slice (j:=2) (e:=14) (c:=1) (by decide) (by decide)
    (by rw [pow_one];exact one_thin _) hb (grid_coprime hc) hd hk hf hu (grid_span h) h₀ he ?_
  rw [show 4+2 = (6:ℕ) by decide,show 14+1=(15:ℕ) by decide,pow_one]
  intro w h'
  refine slope_total (w:=w) (R:=(b:ℤ)*(Q:ℤ)^15) (D:=(D:ℤ)) (A:=A) (C:=C) (J:=(J:ℤ)) hx ht' ?_ h'
    (by omega) (by exact_mod_cast h₂)
  intro i hi
  simpa only [sub_zero] using hj i hi

end

end Steps.Curve
