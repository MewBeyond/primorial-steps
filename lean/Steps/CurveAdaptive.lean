import Steps.CurveSlopeMargin
import Steps.CurveLineGroup

/-! Use the largest observed distance to the nearer end to choose the subdivision length. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma adaptive_buckets {d : ℕ → ℕ} {r K : ℕ}
    (hn : 0 < N)
    (hg : ∀ v, v*N^8 ≤ r → v^3 < K)
    (hv : ∀ i ∈ S, d i ≤ r)
    (he : ∀ i ∈ S, ∀ j ∈ S, x i-x j = d i-d j ∨ x i-x j = d j-d i)
    (hh : ∀ R ⊆ S, (∀ i ∈ R, ∀ j ∈ R, ((x i:ℤ)-x j).natAbs^3 < K) → R.card ≤ N) :
    S.card ≤ N^8*N := by
  have hr := Nat.succ_pos r
  rw [← card_range (N^8)]
  apply by_cover _ (fun v i => d i*N^8/(r+1) = v)
  · intro i hi
    refine ⟨_,mem_range.mpr ?_,rfl⟩
    rw [Nat.div_lt_iff_lt_mul hr,mul_comm (N^8)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le (hv _ hi)) (Nat.pow_pos hn)
  intro R hR _ v _ hf
  have bound (i) (hi : i ∈ R) (j) (hj : j ∈ R) : (x i-x j)*N^8 < r+1 := by
    have eq := (hf i hi).trans (hf j hj).symm
    rcases he _ (hR hi) _ (hR hj) with hl|hl
    · rw [hl];exact bin_size hr eq
    rw [hl];exact bin_size hr eq.symm
  refine hh _ hR ?_
  intro i hi j hj
  refine hg _ ?_
  rcases le_total (x i) (x j) with h|h
  · rw [show ((x i:ℤ)-x j).natAbs=x j-x i by omega]
    exact Nat.le_of_lt_succ (bound j hj i hi)
  rw [show ((x i:ℤ)-x j).natAbs=x i-x j by omega]
  exact Nat.le_of_lt_succ (bound i hi j hj)

def nearest (x : ℕ → ℕ) (i k j : ℕ) := min (x j-x i) (x k-x j)

lemma adaptive_ends {r K k : ℕ}
    (hn : 0 < N) (hmin : ∀ j ∈ S, x i ≤ x j) (hmax : ∀ j ∈ S, x j ≤ x k)
    (hg : ∀ v, v*N^8 ≤ r → v^3 < K)
    (hv : ∀ j ∈ S, nearest x i k j ≤ r)
    (hh : ∀ R ⊆ S, (∀ i ∈ R, ∀ j ∈ R, ((x i:ℤ)-x j).natAbs^3 < K) → R.card ≤ N) :
    S.card ≤ 2*(N^8*N) := by
  let test := fun j => x j-x i ≤ r
  rw [← filter_card_add_filter_neg_card_eq_card (s:=S) test,two_mul]
  refine Nat.add_le_add ?_ ?_
  · have hs := filter_subset test S
    refine adaptive_buckets (x:=x) (d:=fun j => x j-x i) hn hg
      (fun _ h' => (mem_filter.mp h').2) ?_ (fun _ h' => hh _ (h'.trans hs))
    intro j hj l hl
    have := hmin _ (hs hj)
    have := hmin _ (hs hl)
    left
    change x j-x l = (x j-x i)-(x l-x i)
    omega
  have hs := filter_subset (fun j => ¬test j) S
  refine adaptive_buckets (x:=x) (d:=fun j => x k-x j) hn hg ?_ ?_
    (fun _ h' => hh _ (h'.trans hs))
  · intro j hj
    have hl := (mem_filter.mp hj).2
    have hh' := hv _ (hs hj)
    unfold nearest at hh'
    unfold test at hl
    change x k-x j ≤ r
    omega
  intro j hj l hl
  have := hmax _ (hs hj)
  have := hmax _ (hs hl)
  right
  change x j-x l = (x k-x l)-(x k-x j)
  omega

end

end Steps.Curve
