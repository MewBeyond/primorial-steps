import Steps.CurveSkewVolume
import Steps.CurveSharpSix
import Steps.CurveNarrowGrid

/-! A shifted or tilted coarse determinant followed by the sharp six-column test. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M Q N m P L D J : ℕ}
  {A C : ℤ} {F : Frame}

def Choice (F : Frame) (U V W J b D : ℕ) :=
  F.size.factorial*U^F.totalU*V^F.saved*W^(F.totalV-F.saved) < b^F.saved ∨
  F.size.factorial*U^F.totalU*J^F.sloped*V^(F.saved-F.sloped)*W^(F.totalV-F.saved) < b^F.saved*D^F.sloped

lemma rebase {x t : ℤ} (h : |(D:ℤ)*(t-T)+A*x+C| ≤ (J:ℤ)) :
    |residual D A (C-(D:ℤ)*T) x (t-0)| ≤ (J:ℤ) := by
  rw [show residual D A (C-(D:ℤ)*T) x (t-0) = (D:ℤ)*(t-T)+A*x+C by unfold residual;ring]
  exact h

theorem steep_grid (h : Grid S x t a b X 0 U W (m^4)) (hc : a.Coprime b)
    (hr : Ready F (m^4) Q N) (ht : b ≤ m^4) (hU : U ≤ m^4) (hb : 0 < b)
    (hd : Rate m N) (hD : 0 < D)
    (hy : ∀ i ∈ S, t i ≤ T+V ∧ T ≤ t i+V)
    (hj : ∀ i ∈ S, |(D:ℤ)*(t i-T:ℤ)+A*(x i-X:ℤ)+C| ≤ (J:ℤ))
    (h₀ : U^3 < b*Q^3) (hs' : 3*J*U^4 < b*D*Q^2)
    (h₁ : Choice F U V W J b D)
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
    (by omega) (by exact_mod_cast ht) hn hc₀ hq hu hf ?_
  · refine sharp_slice (Z:=(D:ℤ)) (A:=A) (C:=C-(D:ℤ)*T) (J:=J) hb ht hU hd (grid_coprime hc)
      hf hu (grid_span h) ?_ (by simpa using hs') h₀ he ?_
    · intro i hi
      have hv := rebase (hj _ hi)
      rw [← Int.natCast_natAbs] at hv
      exact_mod_cast hv
    intro w h'
    refine slope_total (w:=w) (R:=(b:ℤ)*(Q:ℤ)^15) (D:=(D:ℤ)) (A:=A) (C:=C) (J:=(J:ℤ)) hx ht' ?_ h'
      (by omega) (by exact_mod_cast h₂)
    intro i hi
    simpa only [sub_zero] using hj i hi
  rcases h₁ with h₁|h₁
  · exact frame_drop hx ht' hw he (by exact_mod_cast h₁)
  exact skew_drop (A:=A) (C:=C) (Z:=(D:ℤ)) (J:=(J:ℤ)) hx
    (fun i hi => by simpa only [residual,sub_zero] using hj _ hi)
    ht' hw he (by omega) (by exact_mod_cast h₁)

end

end Steps.Curve
