import Steps.CurveExactSize
import Steps.CurveTrioSlice

/-! The narrow eight columns form a two-block member of the same family. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {U V W a b X : ℤ}

def octet : Frame := ⟨2,1⟩

lemma octet_shape : octet.totalU = 13 ∧ octet.totalV = 5 ∧ octet.saved = 3 := by
  obtain ⟨h₁,h₂,h₃⟩ := octet.formulas
  norm_num only [octet] at h₁ h₂ h₃ ⊢
  omega

lemma octet_monomial (x t : ℤ) (k : Fin 8) :
    mon x t 2 k.val = thin x t k.val := by
  by_cases hk : k.val < 3
  · have he : k.val < width 2 0 := hk
    obtain ⟨hv,hu⟩ := lookup he
    rw [show offset 2 0=0 by decide,zero_add] at hv hu
    simp [mon,thin,hk,hv,hu]
  have he : k.val-3 < width 2 1 := by change k.val-3 < 5;omega
  obtain ⟨hv,hu⟩ := lookup he
  rw [show offset 2 1+(k.val-3) = k.val by change 3+(k.val-3) = k.val;omega] at hv hu
  simp [mon,thin,hk,hv,hu,mul_comm]

lemma octet_bound (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ W)
    (hi : ∀ i ∈ S, |(X+u i)^2*y i-a| ≤ V) (hX : 0 < X)
    {w : Fin 8 → ι} (hw : ∀ i, w i ∈ S) :
    |(narrow u y w).det| *(X^2)^3 ≤ (Nat.factorial 8:ℤ)*U^13*V^3*W^2 := by
  have hv := @exact_size ι S u y U V W a X octet hx hy hi hX
  obtain ⟨ha,hb,hc⟩ := octet_shape
  have he : raw 2 u y w = narrow u y w := by
    ext i k
    exact octet_monomial _ _ k
  rw [ha,hb,hc,show (5:ℕ)-3=2 by decide,show octet.r=2 by rfl] at hv
  rw [← he]
  rw [show octet.size = 8 by rfl] at hv
  exact hv hw

lemma octet_strict {R : ℤ} (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ W)
    (hi : ∀ i ∈ S, |(X+u i)^2*y i-a| ≤ V) (hX : 0 < X)
    (hv : (Nat.factorial 8:ℤ)*U^13*V^3*W^2 < R*(X^2)^3)
    {w : Fin 8 → ι} (hw : ∀ i, w i ∈ S) : |(narrow u y w).det| < R :=
  lt_of_mul_lt_mul_right (lt_of_le_of_lt (octet_bound hx hy hi hX hw) hv) (by positivity)

end

end Steps.Curve
