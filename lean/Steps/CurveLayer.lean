import Steps.CurveIndex

/-! One triangular step inserts one further factor of the modular equation. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {j i k d n l r : ℕ}

def mon (x t : ℤ) (r k : ℕ) := x^udeg r k*t^vdeg r k

def layerTerm (x t X a : ℤ) (d j i : ℕ) :=
  x^(i-2*d)*t^(j-d)*((X+x)^2*t-a)^d

def lifted (x t X a : ℤ) (r d k : ℕ) :=
  layerTerm x t X a (min d (depth r k)) (vdeg r k) (udeg r k)

def back (r k : ℕ) := offset r (vdeg r k-1)+(udeg r k-2)

lemma get_term (x t X a : ℤ) (hi : i < width r j) (hd : 2*d ≤ i) (hj : d ≤ j) :
    lifted x t X a r d (offset r j+i) = layerTerm x t X a d j i := by
  obtain ⟨hv,hu⟩ := lookup hi
  rw [lifted,depth,hv,hu,min_eq_left (show d ≤ min j (i/2) by omega)]

lemma layer_step (x t X a : ℤ) (hi : 2*d ≤ i) (hj : d ≤ j) :
    layerTerm x t X a (d+1) (j+1) (i+2) =
      layerTerm x t X a d (j+1) (i+2) +
      layerTerm x t X a d (j+1) (i+1)*(2*X) +
      layerTerm x t X a d (j+1) i*X^2 +
      layerTerm x t X a d j i*(-a) := by
  unfold layerTerm
  rw [show i+2-2*(d+1)=i-2*d by omega,show j+1-(d+1)=j-d by omega,
    show i+2-2*d=i-2*d+2 by omega,show i+1-2*d=i-2*d+1 by omega,
    show j+1-d=j-d+1 by omega,pow_add,pow_add,pow_add,pow_succ]
  ring

lemma step_index (h : d < depth r k) : 2 ≤ k ∧ back r k < k := by
  have he := decompose r k
  unfold depth at h
  have hv := (offset_strict r).monotone (Nat.sub_le (vdeg r k) 1)
  unfold back
  omega


end

end Steps.Curve
