import Steps.RunClass

/-! Root-scale control passes through the multiplier sum. -/

namespace Steps.Slope.Race

open Filter Topology Finset Steps.Inverse Steps.Contour Steps.Sampling
open scoped Classical BigOperators

noncomputable section
variable {S : Set ℕ} {b j r : ℕ} {γ : ℝ} {s : ℕ → ℕ}

lemma half_prime (hb : b ∈ S) (hj : j ∈ units b) (hr : r.Coprime b)
    (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1) (ht : Steps.Inverse.edge S = 1/2) :
    RootControl (fun i => classPrime b r j i - classPrime b r j (s i)) := by
  have h₁ := half_ap hb hj hr h hp hu ht
  have h₂ := half_gap hj r (v:=id) tendsto_id
    (Eventually.of_forall fun m => by
      change (m:ℝ) ≤ 2*m
      linarith [Nat.cast_nonneg (α:=ℝ) m])
  have h₃ := half_gap hj r (h.limit hp) ((h.close hp).mono fun _ e => e.2)
  refine (h₁.add (h₂.sub h₃)).bound (Eventually.of_forall fun i => ?_)
  simp only [smallGap,id]
  exact le_of_eq (congrArg norm (by ring))

lemma half_theta (hb : b ∈ S) (hj : j ∈ units b) (hr : r ∈ units b)
    (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1) (ht : Steps.Inverse.edge S = 1/2) :
    RootControl (fun i => inClass b r j i - inClass b r j (s i)) := by
  obtain ⟨u,hu',heq⟩ := reindex ((mem_units.mp hr).1.trans_le (mem_units.mp hr).2.1)
    (mem_units.mp hr).2.2 hj
  have he : inClass b r j = classPrime b u j := by
    funext i
    rw [inClass,theta,heq,classPrime,dilate]
  rw [he]
  exact half_prime hb hj hu' h hp hu ht

lemma half_rep (hb : b ∈ S) (hr : r ∈ units b)
    (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1) (ht : Steps.Inverse.edge S = 1/2) :
    RootControl (fun i => repError b r i - repError b r (s i)) := by
  have hf := phi_pos ((mem_units.mp hr).1.trans_le (mem_units.mp hr).2.1)
  have hv := RootControl.fin (s:=units b) (fun _ hj => half_theta hb hj hr h hp hu ht)
  refine (hv.scale (phi b)⁻¹).bound ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (h.limit hp).eventually (eventually_gt_atTop (0:ℕ))] with n hn hs
  rw [sum_sub_distrib,sum_class hr hn,sum_class hr hs,← mul_sub,
    inv_mul_cancel_left₀ hf.ne']


end

end Steps.Slope.Race
