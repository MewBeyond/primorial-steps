import Steps.MeshTheta
import Steps.LawProved

/-! A fixed denominator cancels and a finite list of competing representatives remains. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


open Steps.Slope

variable {b r : ℕ} {S : Set ℕ} {γ : ℝ} {s : ℕ → ℕ} {τ : Line}

lemma rep_motion (hb : b ∈ S) (hr : r ∈ units b)
    (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1) (ht : edge S - γ/16 ≤ τ.val) :
    Beyond τ (fun i => repError b r i - repError b r (s i)) := by
  have hf := phi_pos ((mem_units.mp hr).1.trans_le (mem_units.mp hr).2.1)
  have hv := Beyond.fin (s:=units b) (fun _ hj => theta_motion hb hj hr h hp hu ht)
  refine (hv.scale (phi b)⁻¹).bound ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (h.limit hp).eventually (eventually_gt_atTop (0:ℕ))] with n hn hs
  rw [sum_sub_distrib,sum_class hr hn,sum_class hr hs,← mul_sub,
    inv_mul_cancel_left₀ hf.ne']

def motionSum (b n m : ℕ) := ∑ r ∈ units b, ‖repError b r n - repError b r m‖

lemma total_motion (hb : b ∈ S) (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1)
    (ht : edge S - γ/16 ≤ τ.val) :
    Beyond τ (fun i => motionSum b i (s i)) :=
  Beyond.fin (fun _ hr => (rep_motion hb hr h hp hu ht).norm)

def Chooses (κ : ℕ → ℕ → ℕ) (b n : ℕ) :=
  (∀ r ∈ units b, difference κ b n ≤ repError b r n) ∧
    ∃ r ∈ units b, difference κ b n = repError b r n

lemma chooses {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, Chooses κ b n := by
  filter_upwards [score_as_cost hb (Steps.PrimeLaw.fixed hb),
      eventually_ge_atTop (4*(b+1))] with n he hn
  refine ⟨fun _ hr => sub_le_sub (minimum_le_cost hr hn (hk b n)) le_rfl,?_⟩
  obtain ⟨r,hr,ht⟩ := he _ (hk b n)
  exact ⟨r,hr,by rw [difference,ht,repError]⟩


end

end Steps.Sampling
