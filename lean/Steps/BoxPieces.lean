import Steps.BoxBins
import Steps.CurveCover

/-! A count for each end of a collinear window, uniformly in the modulus. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b U V W X Z K z i j : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma end_pieces {d : ℕ → ℕ}
    (s : Scale m N B) (hk : 0 < K)
    (hg₃ : ∀ d : ℕ, d*K < grain N b → d^3 < b)
    (hc : a.Coprime b) (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hw : Inside S x X Z) (ht : Tight m N P a b Z)
    (hv : ∀ i ∈ S, d i < grain N b)
    (he : ∀ i ∈ S, ∀ j ∈ S, x i-x j = d i-d j ∨ x i-x j = d j-d i) :
    S.card ≤ K*3^b.primeFactors.card := by
  have hg := grain_pos s.start b
  rw [← card_range K]
  apply Steps.Curve.by_cover _ (fun v i => d i*K/grain N b = v)
  · intro i hi
    refine ⟨_,mem_range.mpr ?_,rfl⟩
    rw [Nat.div_lt_iff_lt_mul hg,mul_comm K]
    exact Nat.mul_lt_mul_of_pos_right (hv _ hi) hk
  intro R hR hr v _ hf
  obtain ⟨i,hi,hmin⟩ := exists_min_image R x hr
  obtain ⟨j,hj,hmax⟩ := exists_max_image R x hr
  have hU : x j-x i ≤ Z := by
    have := hw _ (hR hi)
    have := hw _ (hR hj)
    omega
  refine line_count hc ((h.sub hR).injective s.square hc) (h.sub hR) (g.sub hR)
    (X:=x i) (fun k hk => ⟨hmin _ hk,?_⟩) (ht.mono hU) (hg₃ _ ?_)
  · have := hmax _ hk
    omega
  have eq := (hf j hj).trans (hf i hi).symm
  rcases he _ (hR hj) _ (hR hi) with hl|hl
  · rw [hl];exact bin_size hg eq
  rw [hl];exact bin_size hg eq.symm

lemma flexible_pieces (s : Scale m N B) (hK : 0 < K)
    (hg₃ : ∀ d : ℕ, d*K < grain N b → d^3 < b)
    (hc : a.Coprime b) (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hw : Inside S x X Z) (ht : Tight m N P a b Z) :
    S.card ≤ 2*(K*3^b.primeFactors.card) := by
  rcases S.eq_empty_or_nonempty with hr|hr
  · simp [hr]
  obtain ⟨i,hi,hmin⟩ := exists_min_image S x hr
  obtain ⟨k,hk,hmax⟩ := exists_max_image S x hr
  let test := fun j => x j-x i < grain N b
  rw [← filter_card_add_filter_neg_card_eq_card (s:=S) test,two_mul]
  refine Nat.add_le_add ?_ ?_
  · have hs := filter_subset test S
    refine end_pieces (d:=fun j => x j-x i) s hK hg₃ hc (h.sub hs) (g.sub hs)
      (fun _ h' => hw _ (hs h')) ht (fun _ h' => (mem_filter.mp h').2) ?_
    intro j hj l hl
    have := hmin _ (hs hj)
    have := hmin _ (hs hl)
    left
    change x j-x l = (x j-x i)-(x l-x i)
    omega
  have hs := filter_subset (fun j => ¬test j) S
  refine end_pieces (d:=fun j => x k-x j) s hK hg₃ hc (h.sub hs) (g.sub hs)
    (fun _ h' => hw _ (hs h')) ht ?_ ?_
  · intro j hj
    have h₁ : grain N b ≤ x j-x i := le_of_not_gt (mem_filter.mp hj).2
    have hy := (Nat.add_sub_of_le (hmin j (hs hj))).symm
    have hz := (Nat.add_sub_of_le (hmax j (hs hj))).symm
    have hv := (triple h g hw ht hi (hs hj) hk hy hz).2 ((grain_pos s.start b).trans_le h₁)
    exact lt_of_not_ge (fun h₂ => (grain_low s b).not_ge
      (by rw [pow_two];exact (Nat.mul_le_mul h₁ h₂).trans hv))
  intro j hj l hl
  have := hmax _ (hs hj)
  have := hmax _ (hs hl)
  right
  change x j-x l = (x k-x l)-(x k-x j)
  omega


lemma both_pieces (s : Scale m N B) (hb : 0 < b) (hp : 0 < P) (hd : b ≤ (P*N^2)^3)
    (hc : a.Coprime b) (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hw : Inside S x X Z) (ht : Tight m N P a b Z) :
    S.card ≤ 2*(bins P N*3^b.primeFactors.card) :=
  flexible_pieces s (Nat.mul_pos hp (Nat.pow_pos s.start) : 0 < bins P N)
    (fun _ => grain_cubic s hb hp hd) hc h g hw ht

end

end Steps.Box
