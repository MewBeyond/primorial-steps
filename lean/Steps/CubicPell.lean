import Steps.SpacingUpper

/-! A Pell family with prescribed powers of two in a residual factor. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma square_units (n : ℕ) :
    ∃ u v : ℕ, u^2 = 1+3*v^2 ∧ 2^n ∣ u-1 ∧ 2^n ∣ v ∧ n+1 ≤ v ∧ 2 ≤ u ∧ 3 ∣ v := by
  induction n with
  | zero => exact ⟨26,15,by decide,by decide,by decide,by decide,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨u,v,h,_,hd,hv,hu,hd3⟩ := ih
    refine ⟨1+6*v^2,2*u*v,?_,?_,?_,?_,?_,?_⟩
    · rw [mul_pow,mul_pow,h];ring
    · rw [Nat.add_sub_cancel_left,pow_succ',show 6*v^2 = 2*(v*(3*v)) by ring]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left hd _)
    · rw [pow_succ',mul_assoc]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right hd _)
    · have hl := Nat.mul_le_mul_right v hu
      linarith only [hl,hv]
    · nlinarith
    exact dvd_mul_of_dvd_right hd3 _

lemma pell_points (n : ℕ) :
    ∃ w y Q : ℕ, (w+5)^2+2 = 3*y^2 ∧ w = 2^n*Q ∧
      n+9 ≤ w ∧ 0 < Q ∧ 2 ≤ y ∧ 3 ∣ y := by
  obtain ⟨u,v,h,h₁,h₂,hv,hu,hv3⟩ := square_units n
  let w := 5*(u-1)+9*v
  have he : w+5 = 5*u+9*v := by unfold w;omega
  obtain ⟨Q,hq⟩ : 2^n ∣ w := dvd_add (dvd_mul_of_dvd_right h₁ _)
    (dvd_mul_of_dvd_right h₂ _)
  refine ⟨w,3*u+5*v,Q,?_,hq,by omega,?_,by omega,?_⟩
  · rw [he]
    nlinarith only [h]
  · exact Nat.pos_of_mul_pos_left (show 0 < 2^n*Q by omega)
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hv3 _)

def extra (s : ℕ) := s^4+9*s^2+81

lemma pell_identity {w y s : ℕ} (hp : (w+5)^2+2 = 3*y^2) (hs : s = y*(w+1)) :
    3*s^6 = 3*27^2 + (w+4)^3*w*extra s := by
  have h : 3*s^2 = 3*9 + (w+4)^3*w := by
    rw [hs,mul_pow,← mul_assoc,← hp]
    ring
  have he := congrArg (fun x : ℕ => x * extra s) h
  unfold extra at he ⊢
  dsimp only at he
  linarith only [he]

lemma pell_bounds {w y s : ℕ} (hp : (w+5)^2+2 = 3*y^2) (hs : s = y*(w+1))
    (hy : 2 ≤ y) :
    w ≤ s ∧ w^2 ≤ 4*s := by
  have ht : w ≤ 2*y := by nlinarith
  rw [hs]
  exact ⟨by nlinarith,by nlinarith [Nat.mul_le_mul_right w ht]⟩

end Steps.Spacing
