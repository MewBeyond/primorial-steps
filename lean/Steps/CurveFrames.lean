import Steps.CurveFrameDrop

/-! Two coarse frames. Exponent checks use closed sums even for a large rank. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
def tall : Frame := ⟨2108,2664⟩
def middle : Frame := ⟨28,24⟩

lemma tall_shape :
    tall.totalU = 1317*25440090 ∧ tall.totalV = 790*25440090 ∧ tall.saved = 542*25440090 := by
  obtain ⟨h₁,h₂,h₃⟩ := tall.formulas
  norm_num only [tall] at h₁ h₂ h₃ ⊢
  omega

lemma middle_shape :
    middle.totalU = 741*50 ∧ middle.totalV = 370*50 ∧ middle.saved = 266*50 := by
  obtain ⟨h₁,h₂,h₃⟩ := middle.formulas
  norm_num only [middle] at h₁ h₂ h₃ ⊢
  omega

variable {N U V W b : ℕ}

lemma scaled_volume {E u v w e k : ℕ} (hk : 0 < k) (hn : E ≤ N)
    (h : N*U^u*V^v*W^w < b^e) :
    E*U^(u*k)*V^(v*k)*W^(w*k) < b^(e*k) := by
  have ht := Nat.pow_lt_pow_left h hk.ne'
  rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul] at ht
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (hn.trans (Nat.le_self_pow hk.ne' N))))) ht

lemma tall_volume (hn : tall.size.factorial ≤ N)
    (h : N*U^1317*V^790 < b^542) :
    tall.size.factorial*U^tall.totalU*V^tall.totalV < b^tall.saved := by
  obtain ⟨h₁,h₂,h₃⟩ := tall_shape
  rw [h₁,h₂,h₃]
  have hh := scaled_volume (W:=1) (w:=0) (u:=1317) (v:=790) (e:=542)
    (U:=U) (V:=V) (b:=b) (by decide : 0 < 25440090) hn (by rwa [pow_zero,mul_one])
  rwa [zero_mul,pow_zero,mul_one] at hh

lemma middle_volume (hn : middle.size.factorial ≤ N)
    (h : N*U^741*V^266*W^104 < b^266) :
    middle.size.factorial*U^middle.totalU*V^middle.saved*W^(middle.totalV-middle.saved) <
      b^middle.saved := by
  obtain ⟨h₁,h₂,h₃⟩ := middle_shape
  rw [h₁,h₂,h₃,show 370*50-266*50 = (104:ℕ)*50 by decide]
  exact scaled_volume (by decide : 0 < 50) hn h

end

end Steps.Curve
