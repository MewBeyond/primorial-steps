import Steps.ShortOuter
import Steps.TestSeven
import Steps.TestNine

/-! Short first steps followed by any fixed number of ordinary steps. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing
open Steps.Coeffs
open UniqueFactorizationMonoid

def Both (k u v : ℕ) : Prop :=
  (∀ {m}, 2 ≤ m → EndGain m k u v) ∧ (∀ {m}, 3 ≤ m → Results m k u v)

theorem from_stream {k u v : ℕ} (hk : 0 < k) (h : Stream k u v pair (fun _ => True)) :
    Both k u v := by
  refine ⟨fun hm => parts_gain hm hk h,fun hm => ?_⟩
  exact ⟨parts_gain (by omega) hk h,savings hk (normal_rows (by omega) hk) h,
    savings hk (reverse_rows hm hk) h⟩

set_option maxHeartbeats 350000
set_option maxRecDepth 8192

theorem seven_short (n : ℕ) :
    let z := Lifting.index 7 n 8784
    Both 7 (z.1+88102*z.2) (z.2*75551) :=
  by
    have h := (short_stream n (by decide : 2 ≤ 7) (by decide : 0 < 1) (by decide : 3 ≤ 7)
      rfl Seven.data simple_outer.1 simple_outer.2)
    dsimp only [height,branch,marked] at h
    norm_num only at h
    exact from_stream (by decide : 0 < 7) h

theorem nine_short (n : ℕ) :
    let z := Lifting.index 9 n 2144
    Both 9 (z.1+229230*z.2) (z.2*203775) :=
  by
    have h := (short_stream n (by decide : 2 ≤ 3) (by decide : 0 < 3) (by decide : 3 ≤ 9)
      rfl Nine.data second_outer.1 second_outer.2)
    dsimp only [height,branch,marked] at h
    norm_num only at h
    exact from_stream (by decide : 0 < 9) h

theorem seven_bound : Both 7 88103 75551 := seven_short 0

theorem nine_bound : Both 9 229231 203775 := nine_short 0

theorem comparison :
    (88453:ℚ)/75852 < 88103/75551 ∧ (7:ℚ)/6 - 88103/75551 = 239/453306 ∧
    (230833:ℚ)/205200 < 229231/203775 ∧ (9:ℚ)/8 - 229231/203775 = 127/1630200 := by
  norm_num

lemma depth_budget {k d w : ℕ} (n : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hw : 2 ≤ w) (hb : w ≤ k*d) :
    let z := Lifting.index k n d
    0 < z.2 ∧ z.2 ≤ z.1 ∧ (w-1)*z.1 ≤ w*z.2 := by
  induction n generalizing d with
  | zero => simp only [Lifting.index,mul_one];omega
  | succ n ih =>
    have h₀ : k*d ≤ k*d*(d-1) := Nat.le_mul_of_pos_right _ (by omega)
    have h₁ : w ≤ k*(k*d*(d-1)) := (hb.trans h₀).trans (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨hp,hle,hg⟩ := ih (hw.trans (hb.trans h₀)) h₁
    simp only [Lifting.index]
    refine ⟨Nat.mul_pos hp (by omega),Nat.le_add_right _ _,?_⟩
    rw [mul_add]
    have h₂ := hg.trans (Nat.mul_le_mul_right _ hb)
    have he : w-1+1=w := Nat.sub_add_cancel (by omega)
    generalize (Lifting.index k n (k*d*(d-1))).2 = b at *
    generalize (Lifting.index k n (k*d*(d-1))).1 = a at *
    calc
      _ ≤ (w-1)*(b*(k*d)) + k*d*b := Nat.add_le_add_left h₂ _
      _ = (w-1+1)*(b*(k*d)) := by ring
      _ = _ := by rw [he]

theorem all_depths (n j : ℕ) :
    let u := Lifting.index 7 n 36
    let v := Lifting.index 9 n 16
    let U := Lifting.index 7 j 8784
    let V := Lifting.index 9 j 2144
    (u.1+350*u.2)*75551 < 88103*(u.2*301) ∧
    (v.1+1602*v.2)*203775 < 229231*(v.2*1425) ∧
    88103*U.2 ≤ U.1+88102*U.2 ∧ 6*(U.1+88102*U.2) < 7*(U.2*75551) ∧
    229231*V.2 ≤ V.1+229230*V.2 ∧ 8*(V.1+229230*V.2) < 9*(V.2*203775) := by
  have h₁ := depth_budget n (by decide : 2 ≤ 7) (by decide : 2 ≤ 36)
    (by decide : 2 ≤ 252) le_rfl
  have h₂ := depth_budget n (by decide : 2 ≤ 9) (by decide : 2 ≤ 16)
    (by decide : 2 ≤ 144) le_rfl
  have h₃ := depth_budget j (by decide : 2 ≤ 7) (by decide : 2 ≤ 8784)
    (by decide : 2 ≤ 2) (by decide)
  have h₄ := depth_budget j (by decide : 2 ≤ 9) (by decide : 2 ≤ 2144)
    (by decide : 2 ≤ 2) (by decide)
  dsimp only at *
  omega

end Steps.Tree
