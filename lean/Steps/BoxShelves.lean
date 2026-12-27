import Steps.BoxShelf

/-! Sum the multiplicative intervals, keeping the number of them explicit. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N a b P V : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

def Sections (m N a b : ℕ) :=
  ∀ {S t x P}, 0 < P → Points m N a b S t x → (∀ i ∈ S, m < t i*N^3) →
    (∀ i ∈ S, m*P < x i*N) → (∀ i ∈ S, x i ≤ m*P) → S.card*N ≤ 42*m

lemma shelves {k : ℕ} (hn' : 0 < N) (cover : Sections m N a b)
    (h : Points m N a b S t x) (hg : ∀ i ∈ S, m < t i*N^3)
    (hu : ∀ i ∈ S, x i ≤ m*N^k) :
    S.card*N ≤ 42*(k+1)*m := by
  induction k generalizing S with
  | zero =>
    exact cover (P:=1) (by decide) h hg
      (fun i hi => by simpa using (h i hi).2.2.1)
      (fun i hi => by simpa using hu i hi)
  | succ k ih =>
    let test := fun i => x i ≤ m*N^k
    have h₁ := ih (h.sub (filter_subset test S)) (fun i hi => hg _ (mem_filter.mp hi).1)
      (fun i hi => (mem_filter.mp hi).2)
    have h₂ := cover (P:=N^(k+1)) (by positivity) (h.sub (filter_subset (fun i => ¬ test i) S))
      (fun i hi => hg _ (mem_filter.mp hi).1)
      (fun i hi => by
        rw [pow_succ,← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (lt_of_not_ge (mem_filter.mp hi).2) hn')
      (fun i hi => hu _ (mem_filter.mp hi).1)
    rw [← filter_card_add_filter_neg_card_eq_card (s:=S) test,add_mul]
    exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

lemma z_height (hn : 0 < N) (hm : 0 < m) (hz : N^180*b^13 ≤ m^30)
    (ht : top m a b ≤ m*b) : top m a b ≤ m^4 := by
  have hb : b ≤ m^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
    rw [← pow_mul]
    exact ((Nat.le_mul_of_pos_left _ (Nat.pow_pos hn)).trans hz).trans
      (Nat.pow_le_pow_right hm (by decide))
  exact ht.trans ((Nat.mul_le_mul_left _ hb).trans_eq (by ring))


end

end Steps.Box
