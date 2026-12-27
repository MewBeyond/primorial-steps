import Steps.LogCells
import Steps.AbelWindow

/-! A summable charge can remove only a vanishing share of any recurring set. -/

namespace Steps.Slope.Race

open Filter Topology Finset Steps.Inverse
open scoped Classical BigOperators

noncomputable section

def Preserves (P : ℕ → Prop) := ∀ Q, Thick Q → Thick (fun n => Q n ∧ P n)

variable {P Q : ℕ → Prop}

lemma Preserves.weaken (hp : Preserves P) (h : ∀ᶠ m : ℕ in atTop, P m → Q m) :
    Preserves Q := by
  intro R hr
  apply (hp R hr).mono
  filter_upwards [h] with m hm v
  exact ⟨v.1,hm v.2⟩

lemma preserved (hp : ∀ᶠ m : ℕ in atTop, P m) : Preserves P := by
  intro R hr
  apply hr.mono
  filter_upwards [hp] with m hm v
  exact ⟨v,hm⟩

lemma Preserves.and (hp : Preserves P) (hq : Preserves Q) :
    Preserves (fun n => P n ∧ Q n) := by
  intro R hr
  exact (hq _ (hp R hr)).mono (Eventually.of_forall fun _ h => ⟨h.1.1,h.1.2,h.2⟩)

lemma preserve_all {ι : Type} (s : Finset ι) {f : ι → ℕ → Prop}
    (h : ∀ i ∈ s, Preserves (f i)) : Preserves (fun n => ∀ i ∈ s, f i n) := by
  induction s using Finset.induction_on with
  | empty => exact preserved (Eventually.of_forall fun _ i hi => (notMem_empty i hi).elim)
  | @insert i s hi ih =>
    refine ((h i (mem_insert_self i s)).and
      (ih (fun k hk => h k (mem_insert_of_mem hk)))).weaken ?_
    exact Eventually.of_forall fun n hn k hk =>
      (mem_insert.mp hk).elim (fun e => e.symm ▸ hn.1) (hn.2 k)

lemma small_tail {h : ℕ → ℝ} (hs : Summable h) (hn : ∀ n, 0 ≤ h n)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ m ∈ S, n ≤ m) → (∑ m ∈ S, h m) ≤ ε := by
  have ht := hs.hasSum.tendsto_sum_nat
  filter_upwards [ht.eventually (lt_mem_nhds (show (∑' m, h m)-ε < ∑' m, h m by linarith))]
    with n hh S hS
  have hd : Disjoint (range n) S := disjoint_left.mpr fun _ hi hj =>
    (not_lt_of_ge (hS _ hj)) (mem_range.mp hi)
  have hv := hs.sum_le_tsum (range n ∪ S) (fun i _ => hn i)
  rw [sum_union hd] at hv
  linarith only [hv,hh]

theorem remove_large {h : ℕ → ℝ} (hs : Summable h) (hn : ∀ n, 0 ≤ h n) :
    Preserves (fun m => (m:ℝ)*h m ≤ 1) := by
  rintro Q ⟨D,hD,c,hc,hQ⟩
  have hd : 0 < (D:ℝ) := by positivity
  let P (m : ℕ) := (m:ℝ) * h m ≤ 1
  refine ⟨D,hD,c/2,by positivity,?_⟩
  filter_upwards [hQ,small_tail hs hn (show 0 < c/2/D by positivity)] with n hq ht
  let S := (Icc n (D*n)).filter Q
  let T := S.filter (fun m => ¬ P m)
  have hi (m : ℕ) (hm : m ∈ T) := mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1
  have h₁ := ht T (fun m hm => (hi m hm).1)
  have h₂ : (T.card:ℝ) ≤ c/2 * n := by
    calc
      _ = ∑ _m ∈ T, (1:ℝ) := by simp
      _ ≤ ∑ m ∈ T, (D:ℝ)*n*h m := by
        refine sum_le_sum (fun m hm => ?_)
        exact (le_of_not_ge (mem_filter.mp hm).2).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (hi m hm).2) (hn m))
      _ = (D:ℝ)*n * ∑ m ∈ T, h m := by rw [mul_sum]
      _ ≤ (D:ℝ)*n * (c/2/D) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by field_simp
  have h₃ : ((S.filter P).card:ℝ) + (T.card:ℝ) = S.card := by
    exact_mod_cast filter_card_add_filter_neg_card_eq_card (s:=S) P
  have h₄ : c*n ≤ (S.card:ℝ) := hq
  have h₅ : c/2*n ≤ ((S.filter P).card:ℝ) := by linarith only [h₂,h₃,h₄]
  refine h₅.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro m hm
  obtain ⟨h₆,h₇⟩ := mem_filter.mp hm
  simp only [mem_filter]
  exact ⟨(mem_filter.mp h₆).1,(mem_filter.mp h₆).2,h₇⟩


end

end Steps.Slope.Race
