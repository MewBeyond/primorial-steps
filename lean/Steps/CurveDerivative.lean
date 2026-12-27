import Steps.CurveFunction

/-! First divided differences reduce to the formal derivative on a residue class. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {M : ℤ} {g : ℕ → ℤ → ℤ}
  {x t z v c p : ℤ} {n j e i k : ℕ}

def diff (g : ℕ → ℤ → ℤ) (k : ℕ) (x : ℤ) := ((k:ℤ)+1)*g (k+1) x

lemma Family.diff (hf : Family (n+1) g) : Family n (diff g) :=
  fun i hi => (constant_poly _).mul (hf (i+1) (by omega))

lemma power_delta (h : z ≡ t [ZMOD p]) (n : ℕ) :
    ∃ w : ℤ, z^(n+1)-t^(n+1)=(z-t)*w ∧ w ≡ ((n:ℤ)+1)*t^n [ZMOD p] := by
  induction n with
  | zero => exact ⟨1,by ring,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨z*w+t^(n+1),?_,?_⟩
    · linear_combination z*hw
    refine ((h.mul he).add_right (t^(n+1))).trans (congrArg (·%p) ?_)
    push_cast
    ring

lemma delta (h : z ≡ t [ZMOD p]) (n : ℕ) (g : ℕ → ℤ → ℤ) (x : ℤ) :
    ∃ w : ℤ, form (n+1) g x z-form (n+1) g x t=(z-t)*w ∧
      w ≡ form n (diff g) x t [ZMOD p] := by
  induction n with
  | zero =>
    refine ⟨g 1 x,?_,?_⟩
    · rw [form_step,form_step,form_const,form_const];ring
    rw [form_const,diff]
    simp
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨v,hv,hv'⟩ := power_delta h (n+1)
    refine ⟨w+v*g (n+2) x,?_,?_⟩
    · rw [form_step _ _ _ (n+1),form_step _ _ _ (n+1)]
      linear_combination hw + g (n+2) x * hv
    rw [form_step (diff g)]
    refine (he.add (hv'.mul_right (g (n+2) x))).trans (congrArg (·%p) ?_)
    rw [diff]
    ring

lemma form_respects (hf : Family n g) (hx : x ≡ v [ZMOD p]) (hy : t ≡ z [ZMOD p]) :
    form n g x t ≡ form n g v z [ZMOD p] := by
  induction n with
  | zero => rw [form_const,form_const];exact (hf _ le_rfl).respects hx
  | succ n ih =>
    rw [form_step,form_step]
    exact (ih hf.restrict).add ((hy.pow _).mul ((hf _ le_rfl).respects hx))


end

end Steps.Curve
