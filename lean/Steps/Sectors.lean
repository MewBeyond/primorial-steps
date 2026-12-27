import Steps.MarkDivisors

/-! A block of three or four multiplications can be repeated. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma arcs {h u v R B j : ℕ} (hs : Sector h u v R) (hb : 1 ≤ B)
    (hu : 256^j*B*v ≤ u) :
    ∃ P Q : ℕ, Arc h u v R ((4-h)*j) P Q ∧ B*Q ≤ P ∧ u*v*(u-v) ∣ Q := by
  induction j generalizing B with
  | zero => exact ⟨1,0,by rw [mul_zero];exact arc_zero _ _ _ _,by simp,dvd_zero _⟩
  | succ j ih =>
    rw [pow_succ,mul_assoc (256^j) 256 B] at hu
    rw [Nat.mul_succ]
    obtain ⟨P,Q,h₀,hp,hd⟩ := ih (by omega : 1 ≤ 256*B) hu
    have hj : 256*B*v ≤ u := by
      rw [mul_assoc] at hu
      exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 256^j)).trans hu
    rw [mul_assoc 256] at hj hp
    have hk := Nat.le_mul_of_pos_left v hb
    obtain ⟨a,b,h₁,s₁,hb'⟩ := h₀.step hs (by omega : 1 ≤ 64*B)
      (by nlinarith only [hj]) (by nlinarith only [hp])
    obtain ⟨c,d,h₂,s₂,hd'⟩ := h₁.step hs (by omega : 1 ≤ 16*B)
      (by nlinarith only [hj]) (by nlinarith only [hb'])
    obtain ⟨e,f,h₃,s₃,hf⟩ := h₂.step hs (by omega : 1 ≤ 4*B)
      (by nlinarith only [hj]) (by nlinarith only [hd'])
    have hh := hs.1
    rcases (show h=1 ∨ h=0 by omega) with rfl|rfl
    · exact ⟨e,f,h₃,by nlinarith only [hf],three_shifts (by omega) s₁ s₂ s₃ hd⟩
    obtain ⟨S,T,h₄,s₄,ht⟩ := h₃.step hs hb (by nlinarith only [hj]) hf
    exact ⟨S,T,h₄,ht,four_shifts (by omega) s₁ s₂ s₃ s₄ hd⟩

theorem arc_power {h u v R B k : ℕ} (hs : Sector h u v R)
    (hk : 4-h ∣ k) (hb : 1 ≤ B) (hu : 256^k*B*v ≤ u) :
    ∃ P Q : ℕ, Arc h u v R k P Q ∧ B*Q ≤ P ∧ u*v*(u-v) ∣ Q := by
  obtain ⟨j,hj⟩ := hk
  have hl : j ≤ k := hj.symm ▸ Nat.le_mul_of_pos_left _ (by have := hs.1;omega)
  obtain ⟨P,Q,ha,hp,hd⟩ := arcs (j := j) hs hb
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < 256) hl))).trans hu)
  exact ⟨P,Q,by rwa [hj],hp,hd⟩

end Steps.Spacing
