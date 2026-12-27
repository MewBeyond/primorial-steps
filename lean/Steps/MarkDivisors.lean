import Steps.NarrowStep

/-! One block transports all three marked linear factors. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma Shift.signed {h u v P Q S T : ℕ} (hh : Shift h u v P Q S T) :
    (S:ℤ)=u*P-v*Q ∧ (T:ℤ)=v*P+(u-h*v)*Q := by
  obtain ⟨ha,hb⟩ := hh
  zify at *
  constructor <;> linarith

lemma three_shifts {u v P Q a b c d S T : ℕ} (hu : v ≤ u)
    (h₁ : Shift 1 u v P Q a b) (h₂ : Shift 1 u v a b c d)
    (h₃ : Shift 1 u v c d S T) (hd : u*v*(u-v) ∣ Q) :
    u*v*(u-v) ∣ T := by
  obtain ⟨z,hz⟩ := hd
  apply Int.ofNat_dvd.mp
  refine ⟨3*(P:ℤ)+((u:ℤ)^3-3*u^2*v+v^3)*z,?_⟩
  rw [h₃.signed.2,h₂.signed.1,h₂.signed.2,h₁.signed.1,h₁.signed.2,hz]
  push_cast [Nat.cast_sub hu]
  ring

lemma four_shifts {u v P Q a b c d e f S T : ℕ} (hu : v ≤ u)
    (h₁ : Shift 0 u v P Q a b) (h₂ : Shift 0 u v a b c d)
    (h₃ : Shift 0 u v c d e f) (h₄ : Shift 0 u v e f S T)
    (hd : u*v*(u-v) ∣ Q) : u*v*(u-v) ∣ T := by
  obtain ⟨z,hz⟩ := hd
  apply Int.ofNat_dvd.mp
  refine ⟨4*((u:ℤ)+v)*P+((u:ℤ)^4-6*u^2*v^2+v^4)*z,?_⟩
  rw [h₄.signed.2,h₃.signed.1,h₃.signed.2,h₂.signed.1,h₂.signed.2,h₁.signed.1,h₁.signed.2,hz]
  push_cast [Nat.cast_sub hu]
  ring

end Steps.Spacing
