import Steps.TwoMoments

/-! Omission of one full interval forces many zero counts at half length. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical

variable {q : ℕ} [NeZero q] {ι : Type} {r : ℕ}

lemma residue_add (x : ZMod q) (j : ℕ) : (x+j).val ≤ x.val+j := by
  have hh : ((↑(x.val+j)):ZMod q) = x+j := by simp
  exact (congrArg ZMod.val hh.symm).le.trans ((ZMod.val_natCast _ _).le.trans (Nat.mod_le _ _))

lemma omitted {s : Finset ι} {a b : ι → ZMod q} {t x : ZMod q}
    (h : ∀ i ∈ s, 2*r ≤ (x+(b i+t*a i)).val) {j : ℕ} (hj : j < r) :
    total s a b r t (x-j) = 0 := by
  apply sum_eq_zero
  intro i hi
  unfold hit
  rw [if_neg]
  intro hc
  have hh := residue_add (x-(j:ZMod q)+(b i+t*a i)) j
  rw [show x-(j:ZMod q)+(b i+t*a i)+(j:ZMod q)=x+(b i+t*a i) by ring] at hh
  have := h i hi
  omega

lemma support_size {s : Finset ι} {a b : ι → ZMod q} {t x : ZMod q} (hr : r ≤ q)
    (h : ∀ i ∈ s, 2*r ≤ (x+(b i+t*a i)).val) :
    #{z : ZMod q | total s a b r t z ≠ 0} ≤ q-r := by
  let f := total s a b r t
  have hh : r ≤ #{z : ZMod q | f z = 0} := by
    refine (card_range r).ge.trans (card_le_card_of_injOn (fun j : ℕ => x-j) ?_ ?_)
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _,omitted h (mem_range.mp hj)⟩
    intro i hi j hj he
    have hg : (i:ZMod q)=(j:ZMod q) := sub_right_injective he
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hg).eq_of_lt_of_lt
      ((mem_range.mp hi).trans_le hr) ((mem_range.mp hj).trans_le hr)
  have hg := filter_card_add_filter_neg_card_eq_card (s := univ) (fun z => f z = 0)
  rw [Finset.card_univ,ZMod.card] at hg
  change #{z : ZMod q | ¬ f z = 0} ≤ q-r
  omega

lemma supported_cauchy {α : Type} [Fintype α] (f : α → ℕ) :
    (∑ x, f x)^2 ≤ #{x | f x ≠ 0} * ∑ x, (f x)^2 := by
  let w (x : α) : ℕ := if f x ≠ 0 then 1 else 0
  have hh (x : α) : w x*f x=f x := by unfold w;split <;> simp_all
  have he (x : α) : w x^2 = if f x ≠ 0 then 1 else 0 := by unfold w;split <;> simp
  have hg := sum_mul_sq_le_sq_mul_sq univ w f
  simp only [hh,he,sum_boole,Nat.cast_id] at hg
  exact hg

end Steps.Grid
