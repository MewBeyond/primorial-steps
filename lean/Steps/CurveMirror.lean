import Steps.CurveFrames

/-! Reverse the horizontal degrees inside every block before using the exact index equation. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {j i k d n l r : ℕ}

def other (r k : ℕ) := width r (vdeg r k)-1-udeg r k

def mirror (r k : ℕ) := offset r (vdeg r k) + other r k

lemma other_lt (r k : ℕ) : other r k < width r (vdeg r k) := by
  have := u_bound r k
  unfold other
  omega

lemma mirror_pair (r k : ℕ) :
    vdeg r (mirror r k) = vdeg r k ∧ udeg r (mirror r k) = other r k :=
  lookup (other_lt r k)

lemma mirror_twice (r k : ℕ) : mirror r (mirror r k) = k := by
  obtain ⟨hv,hu⟩ := mirror_pair r k
  have he : other r (mirror r k) = udeg r k := by
    rw [other,hv,hu,other]
    have := u_bound r k
    omega
  rw [mirror,hv,he,decompose]

def mirrorFin (F : Frame) (k : Fin F.size) : Fin F.size :=
  ⟨mirror F.r k.val,by
    have hl := degrees (s:=F.s) (r:=F.r) k.isLt
    refine (Nat.add_lt_add_left (other_lt F.r k.val) _).trans_le ?_
    rw [← block_end]
    exact (offset_strict F.r).monotone (Nat.succ_le_succ hl.1)⟩

def mirrorPerm (F : Frame) : Equiv.Perm (Fin F.size) :=
  Function.Involutive.toPerm (mirrorFin F)
    (fun k => Fin.ext (mirror_twice F.r k.val))

def flippedTerm (x t X a : ℤ) (r d k : ℕ) :=
  let e := min d (depth r k)
  x^other r k*t^(vdeg r k-e)*((X+x)^2*t-a)^e

lemma flipped_get (x t X a : ℤ) (hi : i < width r j) (hd : 2*d ≤ i) (hj : d ≤ j) :
    flippedTerm x t X a r d (offset r j+i) =
      x^(r+2*j-i)*t^(j-d)*((X+x)^2*t-a)^d := by
  obtain ⟨hv,hu⟩ := lookup hi
  simp only [flippedTerm,other,depth,hv,hu,min_eq_left (show d ≤ min j (i/2) by omega)]
  simp [width]

lemma flipped_step (x t X a : ℤ) (hi : i < width r j) (hj : d ≤ j) :
    x^(r+2*(j+1)-(i+2))*t^(j+1-(d+1))*((X+x)^2*t-a)^(d+1) =
      x^(r+2*(j+1)-(i+2))*t^(j+1-d)*((X+x)^2*t-a)^d*X^2 +
      x^(r+2*(j+1)-(i+1))*t^(j+1-d)*((X+x)^2*t-a)^d*(2*X) +
      x^(r+2*(j+1)-i)*t^(j+1-d)*((X+x)^2*t-a)^d +
      x^(r+2*j-i)*t^(j-d)*((X+x)^2*t-a)^d*(-a) := by
  unfold width at hi
  rw [show r+2*(j+1)-(i+2) = r+2*j-i by omega,
    show r+2*(j+1)-(i+1) = r+2*j-i+1 by omega,
    show r+2*(j+1)-i = r+2*j-i+2 by omega,show j+1-d=j-d+1 by omega,
    Nat.add_sub_add_right,pow_add,pow_add,pow_add,pow_succ]
  ring

lemma flipped_slot (x t X a : ℤ) (hi : i+2 < width r (j+1)) (hd : 2*d ≤ i) (hj : d ≤ j) :
    let k := offset r (j+1)+(i+2)
    flippedTerm x t X a r (d+1) k = flippedTerm x t X a r d k * X^2 +
      flippedTerm x t X a r d (k-1)*(2*X) +
      flippedTerm x t X a r d (k-2) +
      flippedTerm x t X a r d (back r k)*(-a) := by
  let k := offset r (j+1)+(i+2)
  have h₁ : k-1 = offset r (j+1)+(i+1) := by unfold k;omega
  have h₂ : k-2 = offset r (j+1)+i := by unfold k;omega
  have h₃ : back r k = offset r j+i := by
    rw [back,(lookup hi).1,(lookup hi).2,Nat.add_sub_cancel,Nat.add_sub_cancel]
  have hw : i < width r j := by unfold width at *;omega
  dsimp only
  rw [h₁,h₂,h₃,flipped_get (d:=d+1) x t X a hi (by omega) (by omega),
    flipped_get (d:=d) x t X a hi (by omega) (by omega),
    flipped_get (d:=d) x t X a (show i+1 < width r (j+1) by omega) (by omega) (by omega),
    flipped_get x t X a (show i < width r (j+1) by omega) hd (by omega),
    flipped_get x t X a hw hd hj]
  exact flipped_step _ _ _ _ hw hj

lemma flipped_formula (x t X a : ℤ) (h : d < depth r k) :
    flippedTerm x t X a r (d+1) k = flippedTerm x t X a r d k * X^2 +
      flippedTerm x t X a r d (k-1)*(2*X) +
      flippedTerm x t X a r d (k-2) +
      flippedTerm x t X a r d (back r k)*(-a) := by
  let j := vdeg r k-1
  let i := udeg r k-2
  unfold depth at h
  have hv : j+1 = vdeg r k := by unfold j;omega
  have hu : i+2 = udeg r k := by unfold i;omega
  have he : offset r (j+1)+(i+2) = k := by rw [hv,hu,decompose]
  have hi : i+2 < width r (j+1) := by rw [hv,hu];exact u_bound r k
  have hx := flipped_slot x t X a hi (d:=d) (by omega) (by omega)
  dsimp only at hx
  rwa [he] at hx

end

end Steps.Curve
