import Steps.MeshLimit

/-! A moving threshold works even with adversarial choices of the samples. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling

variable {S : Set ℕ} {bs : ℕ → ℕ} {γ : ℝ} {T : ℕ → Set ℝ}

theorem sample_diagonal (ha : Exhausts bs S) (hp : 0 < γ) (hv : γ ≤ 1)
    (h : ∀ᶠ n in atTop, SampleTest γ (bs n) (T n))
    {σ : ℕ → ℝ} {u : ℝ} (hσ : Tendsto σ atTop (𝓝 u)) (hu : ∀ᶠ n in atTop, u < σ n) :
    ((∃ᶠ n in atTop, σ n ∈ T n) ↔ edge S ≤ u) ∧
    ((∀ᶠ n in atTop, σ n ∈ T n) ↔ edge S ≤ u) := by
  have grow : edge S ≤ u → ∀ᶠ n in atTop, σ n ∈ T n := by
    intro he
    filter_upwards [h,ha.1,hu] with n hn hb hs
    exact hn.above hp hb.1 hb.2 (he.trans_lt hs)
  have shrink : (∃ᶠ n in atTop, σ n ∈ T n) → edge S ≤ u := by
    intro hf
    by_contra! hne
    obtain ⟨x,hl,hr⟩ := exists_between hne
    apply hf
    filter_upwards [h,sample_uniform ha hp hv hr,hσ.eventually (gt_mem_nhds hl)] with n hn hb hs ht
    exact (not_lt_of_ge (csInf_le hn.bounded ht)) (lt_trans hs (hb _ hn).1)
  exact ⟨⟨shrink,fun he => (grow he).frequently⟩,⟨fun hv => shrink hv.frequently,grow⟩⟩


end

end Steps.Inverse
