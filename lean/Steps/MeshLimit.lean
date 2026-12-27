import Steps.MeshRead

/-! Uniformity over all displacement constants, order tables, exponents and sample rules. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling


variable {S : Set ℕ} {bs : ℕ → ℕ} {γ : ℝ} {T : ℕ → Set ℝ}

theorem sample_uniform (ha : Exhausts bs S) (hp : 0 < γ) (hu : γ ≤ 1)
    {x : ℝ} (hx : x < edge S) :
    ∀ᶠ n in atTop, ∀ T, SampleTest γ (bs n) T → x < sInf T ∧ sInf T ≤ edge S := by
  obtain ⟨y,hy,he⟩ := exists_between (max_lt hx
    (show edge S - γ/16 < edge S by linarith))
  obtain ⟨hxy,hδ⟩ := max_lt_iff.mp hy
  filter_upwards [ha.1,uniform_edges ha he] with n hn hf T ht
  refine ⟨hxy.trans_le (le_csInf (ht.nonempty hp hn.1 hn.2) ?_),ht.upper hp hn.1 hn.2⟩
  intro t h
  by_contra! hl
  obtain ⟨κ,s,E,hk,hs,ho,hg⟩ := ht
  have hm := ho.project hk hn.1 hn.2 hs hp hu hg h hl hδ he
  have hg' := powers_fit (between_loss κ (bs n)) (p:=fun _ => 1)
    (Eventually.of_forall fun _ => le_rfl)
  exact (not_lt_of_ge (csInf_le hg'.bounded hm)) (hf κ hk _ hg').1

theorem sample_limit (ha : Exhausts bs S) (hp : 0 < γ) (hu : γ ≤ 1)
    (h : ∀ᶠ n in atTop, SampleTest γ (bs n) (T n)) :
    Tendsto (fun n => sInf (T n)) atTop (𝓝 (edge S)) := by
  refine tendsto_order.2 ⟨fun x hx => ?_,fun x hx => ?_⟩
  · filter_upwards [h,sample_uniform ha hp hu hx] with n hn hb
    exact (hb _ hn).1
  filter_upwards [h,ha.1] with n hn hb
  exact (hn.upper hp hb.1 hb.2).trans_lt hx


end

end Steps.Inverse
