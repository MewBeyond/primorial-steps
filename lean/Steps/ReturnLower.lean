import Steps.ReturnOverlap
import Steps.ReturnEstimates

/-! Uniform failure bounds for all positive affine maps within the size constraint. -/

namespace Steps.Returns

open Finset Filter Steps.Sieve
open scoped Classical BigOperators

noncomputable section

variable {m n p q s t X Y U V H D i j r : ℕ} {c δ : ℝ}

open Real

def Supported (X Y : ℕ) :=
  ∀ p : ℕ, p.Prime → p ≤ 48*Y → ∀ r : ℕ, ¬p^2 ∣ r → X ≤ 2*p^2 * below X r (p^2)

lemma price (hw : Supported X Y) (hy : 0 < Y) (hp : p.Prime)
    (hu : p ≤ 48*Y) (hr : ¬p^2 ∣ r) :
    (X:ℝ)/(4608*(Y:ℝ)^2) ≤ ((belowSet X r (p^2)).card:ℝ) := by
  have hx := (hw p hp hu r hr).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)))
  rw [div_le_iff₀ (by positivity),mul_comm _ (4608*(Y:ℝ)^2)]
  rw [show 4608*(Y:ℝ)^2=2*(48*(Y:ℝ))^2 by ring]
  unfold below at hx
  exact_mod_cast hx

theorem lower (hw : Supported X Y) (hy : 512 ≤ Y) (hx : 0 < X)
    (hn : 0 < t*s^2) (hu : t*s^2 ≤ 4^(6*Y)) :
    let e := failures X (affine s t)
    (X:ℝ) ≤ 36864*e*Y*log Y ∨ (X:ℝ)^2 ≤ 42467328*e*((Y:ℝ)^4+X) := by
  let A := uncovered Y (t*s^2)
  have hk := uncovered_many hy hn hu
  have hp : 0 < A.card := by
    by_contra! he
    have hz : (uncovered Y (t*s^2)).card = 0 := Nat.eq_zero_of_le_zero he
    rw [hz,Nat.cast_zero,mul_zero,zero_mul] at hk
    exact (show (0:ℝ)<Y by positivity).not_ge hk
  have hr (p) : ∃ r, p ∈ A → ¬p^2 ∣ r ∧ belowSet X r (p^2) ⊆ failed X s t := by
    by_cases h : p ∈ A
    · obtain ⟨_,h',_,hd⟩ := uncovered_mem.mp h
      obtain ⟨r,hv⟩ := selected_class h' hd X
      exact ⟨r,fun _ => hv⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose r hr using hr
  apply lower_choice (by positivity) (by linarith [log_scale hy]) (by positivity) hk
  refine alternatives (F:=fun p => belowSet X (r p) (p^2)) (E:=failed X s t) hp
    (fun _ h => (hr _ h).2) (by positivity) (by positivity) ?_ ?_
  · intro p hp q hq h
    obtain ⟨_,hp,hl,_⟩ := uncovered_mem.mp hp
    obtain ⟨_,hq,hr,_⟩ := uncovered_mem.mp hq
    exact pair_bound (by omega) hp hq h hl hr _ _
  intro p hp
  obtain ⟨hu,hh,_⟩ := uncovered_mem.mp hp
  exact price hw (by omega) hh hu (hr _ hp).1

lemma support_limit (hc : c < 679/1826) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, (Y:ℝ) ≤ (X:ℝ)^c → Supported X Y := by
  obtain ⟨d,h₁,h₂⟩ := exists_between hc
  filter_upwards [witnesses h₂,eventually_gt_atTop 0,
    (go_up (sub_pos.mpr h₁)).eventually (eventually_ge_atTop 48)] with X hh hx he
  intro Y hy p hp hl
  apply hh p hp
  calc
    _ ≤ 48*(Y:ℝ) := by exact_mod_cast hl
    _ ≤ (X:ℝ)^(d-c)*(X:ℝ)^c := mul_le_mul he hy (by positivity) (by positivity)
    _ = _ := by rw [← rpow_add (show (0:ℝ) < X by exact_mod_cast hx),sub_add_cancel]

theorem lower_uniform (hc : c < 679/1826) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, 512 ≤ Y → (Y:ℝ) ≤ (X:ℝ)^c →
      ∀ s t : ℕ, 0 < t*s^2 → t*s^2 ≤ 4^(6*Y) →
        let e := failures X (affine s t)
        (X:ℝ) ≤ 36864*e*Y*log Y ∨ (X:ℝ)^2 ≤ 42467328*e*((Y:ℝ)^4+X) := by
  filter_upwards [support_limit hc,eventually_gt_atTop 0] with X hh hx
  exact fun Y hy hl _ _ => lower (hh Y hl) hy hx


end

end Steps.Returns
