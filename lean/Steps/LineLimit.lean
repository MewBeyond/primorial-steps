import Steps.LineBounds
import Steps.LinePower

/-! Uniform convergence of the critical exponents and the diagonal tests. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
variable {S : Set ℕ} {bs : ℕ → ℕ}

theorem uniform_edges (ha : Exhausts bs S) {x : ℝ} (hx : x < edge S) :
    ∀ᶠ n in atTop, ∀ κ, OrderOK κ → ∀ T, Fits κ (bs n) T → x < sInf T ∧ sInf T ≤ edge S := by
  obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup ⟨_,half_level S⟩ hx
  rcases hy with rfl|⟨q,hq,hs,χ,z,hl,hu,hz,rfl⟩
  · filter_upwards [ha.1] with n hn κ hk T h
    exact ⟨hxy.trans_le (h.lower hk hn.1),h.upper hk hn.1 hn.2⟩
  filter_upwards [ha.1,ha.2 q hs χ z hl hu hz] with n hn hc κ hk T h
  exact ⟨hxy.trans_le (h.visible hk hn.1 hc.1 χ hu hz hc.2),h.upper hk hn.1 hn.2⟩

variable {κ : ℕ → ℕ → ℕ → ℕ} {T : ℕ → Set ℝ}

theorem critical_limit (ha : Exhausts bs S)
    (h : ∀ᶠ n in atTop, OrderOK (κ n) ∧ Fits (κ n) (bs n) (T n)) :
    Tendsto (fun n => sInf (T n)) atTop (𝓝 (edge S)) := by
  refine tendsto_order.2 ⟨fun x hx => ?_,fun x hx => ?_⟩
  · filter_upwards [h,uniform_edges ha hx] with n hn hb
    exact (hb _ hn.1 _ hn.2).1
  filter_upwards [h,ha.1] with n hn hb
  exact (hn.2.upper hn.1 hb.1 hb.2).trans_lt hx

theorem diagonal (ha : Exhausts bs S)
    (h : ∀ᶠ n in atTop, OrderOK (κ n) ∧ Fits (κ n) (bs n) (T n))
    {σ : ℕ → ℝ} {u : ℝ} (hσ : Tendsto σ atTop (𝓝 u)) (hu : ∀ᶠ n in atTop, u < σ n) :
    ((∃ᶠ n in atTop, σ n ∈ T n) ↔ edge S ≤ u) ∧
    ((∀ᶠ n in atTop, σ n ∈ T n) ↔ edge S ≤ u) := by
  have grow : edge S ≤ u → ∀ᶠ n in atTop, σ n ∈ T n := by
    intro he
    filter_upwards [h,ha.1,hu] with n hn hb hs
    exact hn.2.above hn.1 hb.1 hb.2 (he.trans_lt hs)
  have shrink : (∃ᶠ n in atTop, σ n ∈ T n) → edge S ≤ u := by
    intro hf
    by_contra! hne
    obtain ⟨x,hl,hr⟩ := exists_between hne
    apply hf
    filter_upwards [h,uniform_edges ha hr,hσ.eventually (gt_mem_nhds hl)] with n hn hb hs ht
    exact (not_lt_of_ge (csInf_le hn.2.bounded ht)) (lt_trans hs (hb _ hn.1 _ hn.2).1)
  exact ⟨⟨shrink,fun he => (grow he).frequently⟩,⟨fun hv => shrink hv.frequently,grow⟩⟩

end

end Steps.Inverse
