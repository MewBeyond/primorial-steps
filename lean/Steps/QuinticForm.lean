import Steps.QuinticOrbit

/-! Verify the polynomial identity over the integers before specializing. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

set_option maxHeartbeats 1100000

lemma degree_twelve (x y : ℤ) :
    (x^2+6*x*y-35*y^2)^5*(x^2-30*x*y+253*y^2) - (x^2-77*y^2)^6 =
    y^5*(1728*(77*x^7+1540*x^6*y-1749*x^5*y^2-168630*x^4*y^3-202125*x^3*y^4+
      7425264*x^2*y^5+7503125*x*y^6-128304638*y^7)) := by ring

lemma fifth_divides {x y a b : ℕ} (hn : x^2 = 1+77*y^2)
    (ha : a = 1+42*y^2+6*x*y) (hb : 1+330*y^2 = 30*x*y+b) :
    1 ≡ a^5*b [MOD y^5] := by
  rw [Nat.modEq_iff_dvd]
  push_cast
  have hg : (x:ℤ)^2 = 1+77*(y:ℤ)^2 := by exact_mod_cast hn
  have hf : (a:ℤ) = 1+42*(y:ℤ)^2+6*x*y := by exact_mod_cast ha
  have he : 1+330*(y:ℤ)^2 = 30*x*y+(b:ℤ) := by exact_mod_cast hb
  have hu : (a:ℤ) = x^2+6*(x:ℤ)*y-35*(y:ℤ)^2 := by linarith
  have hv : (b:ℤ) = x^2-30*(x:ℤ)*y+253*(y:ℤ)^2 := by linarith
  have h := degree_twelve x y
  rw [← hu,← hv,show (x:ℤ)^2-77*(y:ℤ)^2 = 1 by linarith,one_pow] at h
  exact ⟨_,h⟩

theorem quintic_data {M x y : ℕ} (h : Orbit M x y) :
    ∃ a b : ℕ, y^2 ≤ a ∧ a ≤ 97*y^2 ∧ 1 < b ∧ b ≤ 91*y^2 ∧ M ∣ b ∧
      1 ≡ a^5*b [MOD y^5] := by
  obtain ⟨hn,hy,_,_,_,he⟩ := h
  obtain ⟨h8,h9⟩ := band77 hn hy
  have hv := Nat.mul_le_mul_right y h9
  have ht := Nat.mul_le_mul_right y h8
  have hl : 30*x*y ≤ 1+330*y^2 := by nlinarith
  let b := 1+330*y^2-30*x*y
  have hb : 1+330*y^2 = 30*x*y+b := by unfold b;omega
  refine ⟨1+42*y^2+6*x*y,b,by nlinarith,by nlinarith,by nlinarith,by nlinarith,
    (Nat.modEq_iff_dvd' hl).mp he.symm,fifth_divides hn rfl hb⟩

end Steps.Spacing
