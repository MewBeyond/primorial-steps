import Steps.RootsOfUnity

/-! An almost equal pair of kth powers, retaining all three old marks. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma power_close {X Y B k : ℕ} (hy : Y ≤ X) (hb : B*k*(X-Y) ≤ X) :
    B*(X^k-Y^k) ≤ X^k := by
  have hq (j : ℕ) : X^(j+1)-Y^(j+1) ≤ (j+1)*(X-Y)*X^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh : X^(j+1+1)-Y^(j+1+1) =
          X*(X^(j+1)-Y^(j+1))+(X-Y)*Y^(j+1) := by
        rw [_root_.pow_succ' X (j+1),_root_.pow_succ' Y (j+1)]
        have hv := Nat.pow_le_pow_left hy (j+1)
        zify [hy,hv,Nat.mul_le_mul hy hv]
        ring
      rw [hh]
      refine (Nat.add_le_add (Nat.mul_le_mul_left X ih) (Nat.mul_le_mul_left (X-Y)
        (Nat.pow_le_pow_left hy (j+1)))).trans_eq ?_
      rw [pow_succ]
      ring
  cases k with
  | zero => simp
  | succ j =>
    apply le_trans (Nat.mul_le_mul_left B (hq j))
    rw [← mul_assoc,← mul_assoc,_root_.pow_succ']
    exact Nat.mul_le_mul_right _ hb

theorem powers_close {h u v R k B : ℕ} (hs : Sector h u v R)
    (hk : 3 ≤ k) (ho : 4-h ∣ k) (hb : 1 ≤ B)
    (hu : 256^k*(6*B*k)*v ≤ u) :
    ∃ X Y : ℕ, 0 < Y ∧ Y < X ∧ X.Coprime Y ∧ (h+2) ∣ X^k-Y^k ∧
      u*v*(u-v)*R^k ∣ X^k-Y^k ∧ B*(X^k-Y^k) ≤ X^k ∧
      X ≤ 2*u^k ∧ u^k ≤ 2^(k+1)*Y := by
  have hh := hs.1
  obtain ⟨P,Q,h₀,hp,hd⟩ := arc_power hs ho (by nlinarith : 1 ≤ 6*B*k) hu
  have hq : 0 < Q := h₀.1.resolve_right (by omega)
  have h₁ : 6*Q ≤ P := (Nat.mul_le_mul_right Q (by nlinarith : 6 ≤ 6*B*k)).trans hp
  have h₂ : (h+1)*Q ≤ 2*Q := Nat.mul_le_mul_right Q (by omega)
  let X := P+Q
  let Y := P-(h+1)*Q
  have he : Y+(h+1)*Q=P := by unfold Y;omega
  obtain ⟨hc,hx,hr⟩ := arc_ends hs h₀ (rfl : X=P+Q) he
  obtain ⟨hw,hm⟩ := absorb_norm hh ho hx hr
  have hl : Y < X := by unfold X;omega
  refine ⟨X,Y,by omega,hl,hc,hw,(Nat.mul_dvd_mul hd (dvd_refl _)).trans hm,
    power_close hl.le ?_,?_,?_⟩
  · rw [show X-Y=(h+2)*Q by omega]
    have hg := Nat.mul_le_mul_left (B*k*Q) (by omega : h+2 ≤ 6)
    unfold X
    nlinarith only [hg,hp,Nat.zero_le Q]
  · have := h₀.2.2.2.2.2.1
    unfold X
    omega
  refine h₀.2.2.2.2.2.2.trans ?_
  rw [pow_succ,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end Steps.Spacing
