import Steps.MeshRounding

/-! Motion of the centered contribution of each multiplier j. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


open Steps.Slope Steps.Slope.Race

def inClass (b r j m : ℕ) := phi b * theta b r j m - (b:ℝ)/j*m

variable {b r j : ℕ} {S : Set ℕ} {γ : ℝ} {s : ℕ → ℕ} {τ : Line}

lemma prime_motion (hb : b ∈ S) (hj : j ∈ units b) (hr : r.Coprime b)
    (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1) (ht : edge S - γ/16 ≤ τ.val) :
    Beyond τ (fun i => classPrime b r j i - classPrime b r j (s i)) := by
  have h₁ := ap_motion hb hj hr h hp hu ht
  have h₂ := small_moment (τ:=τ) hj r (s:=id) tendsto_id
    (Eventually.of_forall fun m => by
      change (m:ℝ) ≤ 2*m
      linarith [Nat.cast_nonneg (α:=ℝ) m])
  have h₃ := small_moment (τ:=τ) hj r (h.limit hp) ((h.close hp).mono fun _ e => e.2)
  refine (h₁.add (h₂.sub_real h₃)).bound (Eventually.of_forall fun i => ?_)
  simp only [smallGap,id]
  exact le_of_eq (congrArg norm (by ring))

lemma theta_motion (hb : b ∈ S) (hj : j ∈ units b) (hr : r ∈ units b)
    (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1) (ht : edge S - γ/16 ≤ τ.val) :
    Beyond τ (fun i => inClass b r j i - inClass b r j (s i)) := by
  obtain ⟨u,hu',heq⟩ := reindex ((mem_units.mp hr).1.trans_le (mem_units.mp hr).2.1)
    (mem_units.mp hr).2.2 hj
  have he : inClass b r j = classPrime b u j := by
    funext i
    rw [inClass,theta,heq,classPrime,dilate]
  rw [he]
  exact prime_motion hb hj hu' h hp hu ht

def repError (b r m : ℕ) := Real.log (cost m r b:ℝ) - rate b*m

lemma sum_class (hr : r ∈ units b) {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ units b, inClass b r j m) = phi b * repError b r m := by
  have hb := (mem_units.mp hr).1.trans_le (mem_units.mp hr).2.1
  rw [repError,split_log hr hm,mul_sub]
  unfold inClass
  rw [sum_sub_distrib,← mul_sum,rate_identity _ hb]


end

end Steps.Sampling
