import Steps.NormShift

/-! Each multiplication loses at most a factor four in the sector bound. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma arc_zero (h u v R : ℕ) : Arc h u v R 0 1 0 := by
  refine ⟨Or.inr rfl,by decide,dvd_zero _,Or.inl ⟨rfl,rfl⟩,?_,?_,?_⟩ <;> simp

lemma Arc.step {h u v R n P Q B : ℕ} (hs : Sector h u v R) (h₀ : Arc h u v R n P Q)
    (hb : 1 ≤ B) (hu : 4*B*v ≤ u) (hp : 4*B*Q ≤ P) :
    ∃ S T : ℕ, Arc h u v R (n+1) S T ∧ Shift h u v P Q S T ∧ B*T ≤ S := by
  have hv := hs.2.1
  have hi : 4*v ≤ u := (Nat.mul_le_mul_right v (by omega : 4 ≤ 4*B)).trans hu
  have hk : 4*Q ≤ P := (Nat.mul_le_mul_right Q (by omega : 4 ≤ 4*B)).trans hp
  have hP : 0 < P := Nat.pos_of_mul_pos_left
    ((Nat.pow_pos (by omega : 0 < u)).trans_le h₀.2.2.2.2.2.2)
  have h₁ : 2*(v*Q) ≤ u*P := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : h*v*Q ≤ u*Q := Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_right _ hs.1).trans (by omega))
  let S := u*P-v*Q
  let T := v*P+u*Q-h*v*Q
  have ha : S+v*Q=u*P := Nat.sub_add_cancel (by omega)
  have hc : T+h*v*Q=v*P+u*Q := Nat.sub_add_cancel (by omega)
  have hd : 0 < T := by have := Nat.mul_pos hv hP;omega
  have ht : Shift h u v P Q S T := ⟨ha,hc⟩
  have he : u*P ≤ 2*S := by omega
  refine ⟨S,T,⟨Or.inl hd,ht.coprime hs h₀,?_,Or.inr ⟨Q,ht.cross hs⟩,ht.norm hs h₀,?_,?_⟩,ht,?_⟩
  · apply (Nat.dvd_add_left (dvd_mul_of_dvd_right h₀.2.2.1 (h*v))).mp
    rw [hc]
    exact Nat.dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right h₀.2.2.1 _)
  · rw [_root_.pow_succ']
    exact (show S ≤ u*P by omega).trans (Nat.mul_le_mul_left _ h₀.2.2.2.2.2.1)
  · rw [_root_.pow_succ',_root_.pow_succ']
    refine (Nat.mul_le_mul_left u h₀.2.2.2.2.2.2).trans ?_
    nlinarith only [Nat.mul_le_mul_left (2^n) he]
  have hi' : 4*B*(v*P) ≤ u*P := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hu
  have hk' : 4*B*(u*Q) ≤ u*P := by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hp
  nlinarith only [hi',hk',he,Nat.mul_le_mul_left (4*B) (by omega : T ≤ v*P+u*Q)]

end Steps.Spacing
