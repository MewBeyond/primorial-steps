import Steps.CurveOctet
import Steps.CurveEquipment

/-! The identity-based estimate applies to both determinants in a common window. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X U V W M Q N m P L : ℕ} {F : Frame}

def FineTest (S : Finset ℕ) (x t : ℕ → ℕ) (b X U Q : ℕ) :=
  U^4 < b*Q^4 ∨
    ∃ (Z A C : ℤ) (J D : ℕ), 0 < D ∧ (2*D)^4 < b ∧ 3*J*U^4 < b*Z.natAbs*D^2 ∧
      ∀ i ∈ S, (residual Z A C ((x i:ℤ)-X) ((t i:ℤ)-0)).natAbs ≤ J

lemma exact_grid (h : Grid S x t a b X 0 U W (m^4)) (hc : a.Coprime b)
    (hr : Ready F (m^4) Q N) (ht : b ≤ m^4) (hU : U ≤ m^4) (hb : 0 < b)
    (hd : Rate m N) (hX : 0 < X)
    (hi : ∀ i ∈ S, a ≤ x i^2*t i ∧ x i^2*t i ≤ a+V)
    (h₀ : U^3 < b*Q^3) (hh : FineTest S x t b X U Q)
    (h₁ : F.size.factorial*U^F.totalU*V^F.saved*W^(F.totalV-F.saved) < (b*X^2)^F.saved)
    (h₂ : Nat.factorial 8*U^13*V^3*W^2 < b^3*Q^28*(X^2)^3) :
    S.card ≤ 21*(N^4*Q) := by
  obtain ⟨u,y,hf,hu,hx,hw,he,rfl,rfl⟩ := h.cast
  obtain ⟨hm,hn,hc₀,hq,hs⟩ := hr
  simp only [Nat.cast_zero] at he hf hw
  have hi' (i) (h' : i ∈ S) :
      |((X:ℤ)+(x i-X:ℤ))^2*(t i-0:ℤ)-a| ≤ (V:ℤ) := by
    rw [add_sub_cancel,sub_zero,abs_le]
    have h₃ : (a:ℤ) ≤ (x i:ℤ)^2*t i := by exact_mod_cast (hi _ h').1
    have h₄ : (x i:ℤ)^2*t i ≤ (a:ℤ)+V := by exact_mod_cast (hi _ h').2
    omega
  have hX' : 0 < (X:ℤ) := by omega
  have ho (w : Fin 8 → ℕ) (h' : ∀ i, w i ∈ S) :
      |(narrow (fun i => (x i:ℤ)-X) (fun i => (t i:ℤ)-0) w).det| <
        (b:ℤ)^3*(Q:ℤ)^28 :=
    by
    have hc' : (Nat.factorial 8:ℤ)*(U:ℤ)^13*(V:ℤ)^3*(W:ℤ)^2 < (b:ℤ)^3*(Q:ℤ)^28*((X:ℤ)^2)^3 := by
      exact_mod_cast h₂
    exact octet_strict (u:=fun i => (x i:ℤ)-X) (y:=fun i => (t i:ℤ)-0)
      (U:=(U:ℤ)) (W:=(W:ℤ)) (V:=(V:ℤ)) (X:=(X:ℤ)) (a:=(a:ℤ))
      (w:=w) (R:=(b:ℤ)^3*(Q:ℤ)^28) hx hw hi' hX' hc' h'
  refine count_frame (u:=fun i => (x i:ℤ)-X) (y:=fun i => (t i:ℤ)-0)
    (F:=F) (b:=(b:ℤ)) ?_ hs (by exact_mod_cast hm)
    (by omega) (by exact_mod_cast ht) hn hc₀ hq hu hf
    (exact_drop hx hw hi' hX' he (by exact_mod_cast h₁))
  rcases hh with hl | ⟨Z,A,C,J,D,hD,hL,hs',hj⟩
  · refine thin_slice (j:=4) (e:=27) (c:=3) (by decide) (by decide) (three_thin _)
      hb (grid_coprime hc) hd.charges (four_options hd hb ht) hf hu (grid_span h) hl he ?_
    rw [show 4+4=(8:ℕ) by decide,show 27+1=(28:ℕ) by decide]
    exact ho
  exact trio_slice hb ht hU hd (grid_coprime hc) hf hu (grid_span h) hj hD hL hs' h₀ he ho

end

end Steps.Curve
