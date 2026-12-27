import Steps.RunJoint

/-! The same center works for both centered products at every nearby length. -/

namespace Steps.Slope.Race

open Filter Topology Finset Steps.Inverse Steps.Contour Steps.Sampling
open scoped Classical BigOperators

noncomputable section

variable {B : Finset ℕ} {z : ℕ × ℕ} {C γ : ℝ}

def Paired (B : Finset ℕ) (z : ℕ × ℕ) (s : Bool) (A D : ℝ) (n : ℕ) :=
  Excursion (entries B) deviation z s A D n ∧ Excursion (entries B) lcmDev z s A D n

theorem long_excursions (hc : 0 ≤ C) (hp : 0 < γ) (hu : γ ≤ 1)
    (he : Steps.Inverse.edge (B : Set ℕ) = 1/2) (h : Signals B) (hz : z ∈ entries B) (s : Bool) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A : ℝ, 0 ≤ A → Thick (Throughout C γ (Paired B z s A D)) := by
  obtain ⟨K,hK,hk⟩ := joint_changes hc hp hu he
  obtain ⟨L,hL,hl⟩ := one_coordinate h hz s
  refine ⟨2*(L+K),by positivity,fun A ha => (hk _ (hl (2*A+K) (by positivity))).mono ?_⟩
  filter_upwards [nearby_lengths C hp 1] with m hm h₁ n hn
  obtain ⟨_,h₂,h₃⟩ := hm n hn
  exact ⟨move_excursion hz ha hL hK h₂ h₃ h₁.1 (fun i hi => (h₁.2 n hn i hi).1),
    move_excursion hz ha hL hK h₂ h₃ h₁.1 (fun i hi => (h₁.2 n hn i hi).2)⟩

lemma contrast {s : Bool} {A D ρ : ℝ} {n : ℕ} (hz : z ∈ entries B) (he : Same B ρ)
    (h : Excursion (entries B) deviation z s (A+D) D n) :
    Margin B z s A n := by
  intro i hi hi'
  have hu := h.1
  have hw := h.2 i hi hi'
  rw [← abs_sign s,abs_le,deviation,center,he _ (entered.mp hi).1] at hw
  rw [deviation,center,he _ (entered.mp hz).1] at hu
  linarith only [hw.1,hu]

lemma Paired.lower {s : Bool} {A A' D : ℝ} {n : ℕ}
    (h : Paired B z s A D n) (ha : A' ≤ A) : Paired B z s A' D n := by
  have hv := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg (n:ℝ))
  exact ⟨⟨hv.trans_lt h.1.1,h.1.2⟩,hv.trans_lt h.2.1,h.2.2⟩


end

end Steps.Slope.Race
