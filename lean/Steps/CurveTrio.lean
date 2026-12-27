import Steps.CurveSharpSix

/-! Only three well-spaced nodes are needed to bound the leading coefficient. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a X Z A C : ℤ}
  {m b K N U J Q : ℕ} {p q : ℕ → ℤ}

theorem quad_trio (hb : 0 < b) (hM : b ≤ m^4) (hw : U ≤ m^4)
    (hd : Rate m N) (hu : Set.InjOn u (S : Set ι))
    (hg : ∀ i ∈ S, ∀ l ∈ S, (u i-u l).natAbs ≤ U)
    {R : Finset ι} (hR : R ⊆ S)
    (hs : ∀ i ∈ R, ∀ l ∈ R, u i ≠ u l → Q ≤ (u i-u l).natAbs)
    (hr : ∀ i ∈ S, (residual Z A C (u i) (y i)).natAbs ≤ J)
    (hh : 3*J*U^4 < b*Z.natAbs*Q^2)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (h : Relation S u y 0 p q) (hq : q 0 ≠ 0) (hp : p 3 = 0) (hc : p 2 ≠ 0)
    (hn : 3 ≤ R.card) : S.card ≤ N := by
  obtain ⟨w,hr',hi⟩ := nodes hn (hu.mono (show (R : Set ι) ⊆ S from hR))
  have hw' : ∀ i, w i ∈ S := fun i => hR (hr' i)
  let r := u ∘ w
  have h₁ : r 0 ≠ r 1 := fun h' => (by decide : (0:Fin 3) ≠ 1) (hi h')
  have h₂ : r 0 ≠ r 2 := fun h' => (by decide : (0:Fin 3) ≠ 2) (hi h')
  have h₃ : r 1 ≠ r 2 := fun h' => (by decide : (1:Fin 3) ≠ 2) (hi h')
  have hgap : tripleGap (r 0) (r 1) (r 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)) (sub_ne_zero.mpr h₃)
  have hgraph (i : Fin 3) : valAt 4 p (r i) + y (w i)*q 0 = 0 := by
    have he := h _ (hw' i)
    rw [val_one] at he
    exact he
  obtain ⟨K,hK,hsize,hkill⟩ := leading_index (mul_ne_zero hq (by omega : (b:ℤ) ≠ 0))
    (neg_ne_zero.mpr hc)
  have ht := sum_from_graph hp (hgraph 0) (hgraph 1) (hgraph 2)
  have hl := cost_of_lead hM hw (hg _ (hw' 0) _ (hw' 1)) (hg _ (hw' 0) _ (hw' 2))
    (hg _ (hw' 1) _ (hw' 2)) hgap hb ht hkill
  have hv := coefficient_bound ht hgap (hr _ (hw' 0)) (hr _ (hw' 1)) (hr _ (hw' 2))
    (hs _ (hr' 0) _ (hr' 1) h₁) (hs _ (hr' 0) _ (hr' 2) h₂) (hs _ (hr' 1) _ (hr' 2) h₃)
  exact (fourth_label hK hu hg he h hp (lead_room hq hh hsize hv) hkill).trans
    (price_labels hd hK hl)

lemma small_balls (hb : 0 < b) (hM : b ≤ m^4) (hd : Rate m N) (hc : IsCoprime (b:ℤ) a)
    (hu : Set.InjOn u (S : Set ι))
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (h : Relation S u y 0 p q) (hq : q 0 ≠ 0) (hp : p 3 = 0)
    (hh : (2*Q)^4 < b) (x : ℤ) :
    (S.filter fun i => (u i-x).natAbs < Q).card ≤ N := by
  let R := S.filter fun i => (u i-x).natAbs < Q
  have hR : R ⊆ S := filter_subset _ _
  refine (quadratic_count hb hc (hu.mono (show (R:Set ι) ⊆ S from hR)) ?_
    (fun i hi => he i (hR hi)) (fun i hi => h i (hR hi)) hq hp).trans
    ((Nat.pow_le_pow_left (by decide : 4 ≤ 5) _).trans (hd.prices hb hM))
  intro i hi j hj hn h'
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hj).2
  exact hh.not_ge ((Nat.le_of_dvd
    (Nat.pow_pos (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn))) h').trans
    (Nat.pow_le_pow_left (by omega : (u i-u j).natAbs ≤ 2*Q) _))

lemma outside_two (hq' : 0 < Q) (hb : ∀ z : ℤ, (S.filter fun i => (u i-z).natAbs < Q).card ≤ N)
    (hn : 2*N < S.card) :
    ∃ R ⊆ S, 3 ≤ R.card ∧ ∀ i ∈ R, ∀ l ∈ R, u i ≠ u l → Q ≤ (u i-u l).natAbs := by
  classical
  let window (x : ι) := S.filter fun i => (u i-u x).natAbs < Q
  have pair (i j) : ∃ k ∈ S, k ∉ window i ∪ window j := by
    by_contra! h
    have := (card_le_card (show S ⊆ window i ∪ window j from fun {k} => h k)).trans
      ((card_union_le _ _).trans (Nat.add_le_add (hb (u i)) (hb (u j))))
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨j,hj,hj'⟩ := pair i i
  obtain ⟨k,hk,hk'⟩ := pair i j
  simp only [window,mem_union,mem_filter,hj,hk,true_and,or_self,not_or,not_lt] at hj' hk'
  have h₁ : i ≠ j := by rintro rfl;simp at hj';omega
  have h₂ : i ≠ k := by rintro rfl;simp at hk';omega
  have h₃ : j ≠ k := by rintro rfl;simp at hk';omega
  refine ⟨{i,j,k},by simp [insert_subset_iff,hi,hj,hk],by simp [h₁,h₂,h₃],?_⟩
  intro v hv w hw hne
  simp only [mem_insert,mem_singleton] at hv hw
  rcases hv with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;> omega

end

end Steps.Curve
