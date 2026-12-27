import Steps.Sectors

/-! Two coprime endpoints. The power difference absorbs the norm
    and the transported marks simultaneously. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma arc_ends {h k u v R P Q X Y : ℕ} (hs : Sector h u v R)
    (ha : Arc h u v R k P Q) (hx : X=P+Q) (hy : Y+(h+1)*Q=P) :
    X.Coprime Y ∧ X=Y+(h+2)*Q ∧ X^2+h*X*Y+Y^2=(h+2)*R^k := by
  obtain ⟨hh,_,_,hw,_⟩ := hs
  obtain ⟨_,hc,hd,_,hr,_⟩ := ha
  have ht : X=Y+(h+2)*Q := by rw [show h+2=h+1+1 by omega,add_mul,one_mul];omega
  refine ⟨?_,ht,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hu hv
    rw [ht] at hu
    have h₁ := (Nat.dvd_add_right hv).mp hu
    have hq := (hp.dvd_mul.mp h₁).elim (fun h => (h.trans hw).trans hd) id
    have hP : p ∣ P := by rw [← hy];exact Nat.dvd_add hv (dvd_mul_of_dvd_right hq _)
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hP hq)
  rw [hx,← hy]
  rw [← hy] at hr
  rcases (show h=0 ∨ h=1 by omega) with rfl|rfl <;> nlinarith only [hr]

lemma absorb_norm {h k X Y Q R : ℕ} (hh : h ≤ 1) (hk : 4-h ∣ k)
    (he : X=Y+(h+2)*Q) (hr : X^2+h*X*Y+Y^2=(h+2)*R^k) :
    (h+2) ∣ X^k-Y^k ∧ Q*R^k ∣ X^k-Y^k := by
  have hd : X^(4-h)-Y^(4-h) ∣ X^k-Y^k := by
    obtain ⟨j,hj⟩ := hk
    rw [hj,pow_mul,pow_mul]
    exact Nat.sub_dvd_pow_sub_pow _ _ _
  suffices (h+2)*(Q*R^k) ∣ X^(4-h)-Y^(4-h) from
    ⟨(dvd_mul_right _ _).trans (this.trans hd),(dvd_mul_left _ _).trans (this.trans hd)⟩
  rcases (show h=0 ∨ h=1 by omega) with rfl|rfl
  · refine ⟨2*(X+Y),Nat.sub_eq_of_eq_add ?_⟩
    change X^4 = _ + Y^4
    rw [he] at hr ⊢
    nlinarith only [congrArg (fun z => z*(2*Q)*(Y+(0+2)*Q+Y)) hr]
  refine ⟨3,Nat.sub_eq_of_eq_add ?_⟩
  change X^3 = _ + Y^3
  rw [he] at hr ⊢
  nlinarith only [congrArg (fun z => z*(3*Q)) hr]

end Steps.Spacing
