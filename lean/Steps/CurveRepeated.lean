import Steps.CurveRegular

/-! Repeated roots pass to the next derivative, preserving a nonzero leading coefficient. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S T : Finset ι} {u y : ι → ℤ} {a b X : ℤ} {g : ℕ → ℤ → ℤ}
  {M N Q p n j e k R : ℕ} {F : Frame}

lemma counted (hb : Slice S u y b Q N) (hu : SupplyAt F.price Q N M)
    (hm : (F.size:ℤ) ≤ (M:ℤ)) (hb0 : b ≠ 0) (hb1 : |b| ≤ (M:ℤ)) (hy : ∀ i ∈ S, |y i| ≤ (M:ℤ))
    (hf : Family n g) (hs : Small S u M e n g) (hn : n ≤ F.s)
    (he : e+n ≤ F.peak) (h : ∀ i ∈ S, form n g (u i) (y i) = 0)
    (hc : ∀ i ∈ S, g n (u i) ≠ 0) : S.card ≤ n*((21*F.s)*N^3*Q) := by
  induction n generalizing e g S with
  | zero =>
    have hem : S = ∅ := eq_empty_of_forall_notMem (fun i hi =>
      hc _ hi (by simpa only [form_const] using h _ hi))
    simp [hem]
  | succ n ih =>
    let P (i : ι) := form n (diff g) (u i) (y i) = 0
    have hr : ∀ T ⊆ S, (∀ i ∈ T, ¬ P i) → T.card ≤ (21*F.s)*N^3*Q := by
      intro T ht ht'
      exact regular (hb.down ht) hu hm hb0 hb1 (fun _ hi => hy _ (ht hi)) hf
        (hs.down ht) (by omega) (by omega) (fun _ hi => h _ (ht hi))
        (fun _ hi => hc _ (ht hi)) ht'
    have hd : ∀ T ⊆ S, (∀ i ∈ T, P i) → T.card ≤ n*((21*F.s)*N^3*Q) := by
      intro T ht ht'
      refine ih (hb.down ht) (fun _ hi => hy _ (ht hi)) hf.diff
        ((hs.down ht).differentiate hm (by omega)) (by omega) (by omega) ht' ?_
      intro i hi
      exact mul_ne_zero (by positivity : (n:ℤ)+1 ≠ 0) (hc _ (ht hi))
    rw [← filter_card_add_filter_neg_card_eq_card (s:=S) P, Nat.succ_mul]
    exact Nat.add_le_add (hd _ (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2))
      (hr _ (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2))


end

end Steps.Curve
