import Steps.CurveGraph
import Steps.CurveCubic

/-! A rational quadratic with small curvature has a large effective denominator. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a X Z A C : ℤ}
  {m b K N U J Q : ℕ} {p q : ℕ → ℤ}

lemma lead_room {D c : ℤ} (hd : D ≠ 0)
    (hh : 3*J*U^4 < b*Z.natAbs*Q^2)
    (hk : (D*(b:ℤ)).natAbs ≤ K*c.natAbs)
    (hg : c.natAbs*Z.natAbs*Q^2 ≤ D.natAbs*(3*J)) : U^4 < K := by
  have hD := Int.natAbs_pos.mpr hd
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hk
  refine Nat.lt_of_mul_lt_mul_right (a:=D.natAbs*(3*J)) ?_
  calc
    _ = D.natAbs*(3*J*U^4) := by ring
    _ < D.natAbs*(b*Z.natAbs*Q^2) := Nat.mul_lt_mul_of_pos_left hh hD
    _ = D.natAbs*b*(Z.natAbs*Q^2) := by ring
    _ ≤ K*c.natAbs*(Z.natAbs*Q^2) := Nat.mul_le_mul_right _ hk
    _ = K*(c.natAbs*Z.natAbs*Q^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hg

lemma cost_of_lead {x y z c D v : ℤ}
    (hb : b ≤ m^4) (hw : U ≤ m^4)
    (hx : (x-y).natAbs ≤ U) (hy : (x-z).natAbs ≤ U) (hz : (y-z).natAbs ≤ U)
    (hne : tripleGap x y z ≠ 0) (hb' : 0 < b)
    (he : tripleGap x y z*c = D*v)
    (hd : ∀ w : ℤ, D*(b:ℤ) ∣ w*c → (K:ℤ) ∣ w) :
    K ≤ (m^4)^4 := by
  have hd' := hd (b*tripleGap x y z) (by
    refine ⟨v,?_⟩
    rw [mul_assoc,he]
    ring)
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr
    (show (b:ℤ)*tripleGap x y z ≠ 0 by exact mul_ne_zero (by omega) hne))
    (Int.natAbs_dvd_natAbs.mpr hd')
  simp only [tripleGap,Int.natAbs_mul,Int.natAbs_natCast] at hl
  calc
    _ ≤ _ := hl
    _ ≤ m^4*((m^4*m^4)*m^4) := Nat.mul_le_mul hb
      (Nat.mul_le_mul (Nat.mul_le_mul (hx.trans hw) (hy.trans hw)) (hz.trans hw))
    _ = _ := by ring

theorem quad_index (hb : 0 < b) (hM : b ≤ m^4) (hw : U ≤ m^4)
    (hd : Rate m N) (hu : Set.InjOn u (S : Set ι))
    (hg : ∀ i ∈ S, ∀ l ∈ S, (u i-u l).natAbs ≤ U)
    (hs : ∀ i ∈ S, ∀ l ∈ S, u i ≠ u l → Q ≤ (u i-u l).natAbs)
    (hr : ∀ i ∈ S, (residual Z A C (u i) (y i)).natAbs ≤ J)
    (hh : 3*J*U^4 < b*Z.natAbs*Q^2)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (h : Relation S u y 0 p q) (hq : q 0 ≠ 0) (hp : p 3 = 0) (hc : p 2 ≠ 0)
    (hn : 3 ≤ S.card) : S.card ≤ N := by
  obtain ⟨w,hw',hi⟩ := nodes hn hu
  let r := u ∘ w
  have h₁ : r 0 ≠ r 1 := fun h' => (by decide : (0:Fin 3) ≠ 1) (hi h')
  have h₂ : r 0 ≠ r 2 := fun h' => (by decide : (0:Fin 3) ≠ 2) (hi h')
  have h₃ : r 1 ≠ r 2 := fun h' => (by decide : (1:Fin 3) ≠ 2) (hi h')
  have hgap : tripleGap (r 0) (r 1) (r 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)) (sub_ne_zero.mpr h₃)
  have hgraph (i : Fin 3) : valAt 4 p (r i) + y (w i)*q 0 = 0 := by
    have he := h _ (hw' i)
    rw [val_one] at he
    exact he
  obtain ⟨K,hK,hsize,hkill⟩ := leading_index (mul_ne_zero hq (by omega : (b:ℤ) ≠ 0))
    (neg_ne_zero.mpr hc)
  have ht := sum_from_graph hp (hgraph 0) (hgraph 1) (hgraph 2)
  have hl := cost_of_lead hM hw (hg _ (hw' 0) _ (hw' 1)) (hg _ (hw' 0) _ (hw' 2))
    (hg _ (hw' 1) _ (hw' 2)) hgap hb ht hkill
  have hv := coefficient_bound ht hgap (hr _ (hw' 0)) (hr _ (hw' 1)) (hr _ (hw' 2))
    (hs _ (hw' 0) _ (hw' 1) h₁) (hs _ (hw' 0) _ (hw' 2) h₂) (hs _ (hw' 1) _ (hw' 2) h₃)
  exact (fourth_label hK hu hg he h hp (lead_room hq hh hsize hv) hkill).trans
    (price_labels hd hK hl)

end

end Steps.Curve
