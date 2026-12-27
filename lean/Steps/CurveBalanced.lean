import Steps.CurveFrames

/-! A frame with 3A = 5B. The horizontal degree cancels at the common prime scale. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
def balanced : Frame := ⟨308751,390448⟩

lemma balanced_shape :
    balanced.totalU = 1455*72413764797200 ∧ balanced.totalV = 873*72413764797200 ∧
    balanced.saved = 599*72413764797200 := by
  obtain ⟨h₁,h₂,h₃⟩ := balanced.formulas
  norm_num only [balanced] at h₁ h₂ h₃ ⊢
  omega

variable {N U V W b : ℕ}

lemma balanced_volume (hn : balanced.size.factorial ≤ N)
    (h : N*U^1455*V^599*W^274 < b^599) :
    balanced.size.factorial*U^balanced.totalU*V^balanced.saved*
      W^(balanced.totalV-balanced.saved) < b^balanced.saved := by
  obtain ⟨h₁,h₂,h₃⟩ := balanced_shape
  rw [h₁,h₂,h₃,show 873*72413764797200-599*72413764797200 =
    (274:ℕ)*72413764797200 by decide]
  exact scaled_volume (by decide : 0 < 72413764797200) hn h

end

end Steps.Curve
