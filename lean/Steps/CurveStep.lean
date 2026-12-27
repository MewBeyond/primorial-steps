import Steps.CurveLayer

/-! The three auxiliary entries exist in earlier columns, including at the ends of blocks. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {j i k d n l r : ℕ}

lemma step_slot (x t X a : ℤ) (hi : i+2 < width r (j+1)) (hd : 2*d ≤ i) (hj : d ≤ j) :
    let k := offset r (j+1)+(i+2)
    lifted x t X a r (d+1) k = lifted x t X a r d k +
      lifted x t X a r d (k-1)*(2*X) +
      lifted x t X a r d (k-2)*X^2 +
      lifted x t X a r d (back r k)*(-a) := by
  let k := offset r (j+1)+(i+2)
  have h₁ : k-1 = offset r (j+1)+(i+1) := by unfold k;omega
  have h₂ : k-2 = offset r (j+1)+i := by unfold k;omega
  have h₃ : back r k = offset r j+i := by
    rw [back,(lookup hi).1,(lookup hi).2,Nat.add_sub_cancel,Nat.add_sub_cancel]
  have hw : i < width r j := by unfold width at *;omega
  dsimp only
  rw [h₁,h₂,h₃,get_term (d:=d+1) x t X a hi (by omega) (by omega),
    get_term (d:=d) x t X a hi (by omega) (by omega),
    get_term (d:=d) x t X a (show i+1 < width r (j+1) by omega) (by omega) (by omega),
    get_term x t X a (show i < width r (j+1) by omega) hd (by omega),
    get_term x t X a hw hd hj]
  exact layer_step _ _ _ _ hd hj

lemma step_formula (x t X a : ℤ) (h : d < depth r k) :
    lifted x t X a r (d+1) k = lifted x t X a r d k +
      lifted x t X a r d (k-1)*(2*X) +
      lifted x t X a r d (k-2)*X^2 +
      lifted x t X a r d (back r k)*(-a) := by
  let j := vdeg r k-1
  let i := udeg r k-2
  unfold depth at h
  have hv : j+1 = vdeg r k := by unfold j;omega
  have hu : i+2 = udeg r k := by unfold i;omega
  have he : offset r (j+1)+(i+2) = k := by rw [hv,hu,decompose]
  have hi : i+2 < width r (j+1) := by rw [hv,hu];exact u_bound r k
  have hx := step_slot x t X a hi (d:=d) (by omega) (by omega)
  dsimp only at hx
  rwa [he] at hx


end

end Steps.Curve
