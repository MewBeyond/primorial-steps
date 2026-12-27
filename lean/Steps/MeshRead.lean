import Steps.MeshCompare

/-! The sample rule and the statistic may both depend on the modulus. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling


open Steps.Contour

def SampleTest (γ : ℝ) (b : ℕ) (T : Set ℝ) :=
  ∃ (κ : ℕ → ℕ → ℕ) (s : ℕ → ℕ) (E : ℕ → ℝ),
    OrderOK κ ∧ Moves γ s ∧ Observes κ b s E ∧ Gauge E T

variable {S : Set ℕ} {γ : ℝ} {b : ℕ} {T : Set ℝ}

lemma SampleTest.bounded (h : SampleTest γ b T) : BddBelow T := by
  obtain ⟨_,_,_,_,_,_,hg⟩ := h
  exact ⟨1/2,fun _ ht => (hg.1 _ ht).1⟩

lemma SampleTest.above (h : SampleTest γ b T) (hp : 0 < γ) (h0 : 0 < b) (hb : b ∈ S)
    {σ : ℝ} (hu : edge S < σ) : σ ∈ T := by
  obtain ⟨κ,s,E,hk,hs,ho,hg⟩ := h
  obtain ⟨t,ht,hσ⟩ := exists_between hu
  obtain ⟨α,hl,ha⟩ := exists_between ht
  have hα := (edge_lower S).trans_lt hl
  refine hg.2 t ((edge_lower S).trans ht.le) ?_ σ hσ
  filter_upwards [ho,hs.close hp,(hs.limit hp).eventually (above_edge hk h0 hb hl),
    absorb ((2:ℝ)^α) ha] with m hE hm hh he
  rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at he
  exact hE.2.trans (hh.trans ((Real.rpow_le_rpow (Nat.cast_nonneg _) hm.2 (by linarith)).trans he))

lemma SampleTest.nonempty (h : SampleTest γ b T) (hp : 0 < γ) (h0 : 0 < b) (hb : b ∈ S) :
    T.Nonempty := ⟨2,h.above hp h0 hb (by linarith [edge_upper S])⟩

lemma SampleTest.upper (h : SampleTest γ b T) (hp : 0 < γ) (h0 : 0 < b) (hb : b ∈ S) :
    sInf T ≤ edge S :=
  le_of_forall_gt_imp_ge_of_dense fun _ hσ =>
    csInf_le h.bounded (h.above hp h0 hb hσ)


end

end Steps.Inverse
