import Steps.BoxData

/-! A common accounting lemma for translated, untranslated and curvature windows. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

def Inside (S : Finset ℕ) (x : ℕ → ℕ) (X U : ℕ) :=
  ∀ i ∈ S, X ≤ x i ∧ x i ≤ X+U

theorem windows {U K C : ℕ} (hU : 0 < U) (hn : 0 < N) (hk : 0 < K)
    (hm : K*N ≤ m) (hx : ∀ i ∈ S, x i*(K*N) ≤ m*U)
    (hw : ∀ (R : Finset ℕ), R ⊆ S → ∀ X, Inside R x X U → R.card ≤ C*K) :
    S.card*N ≤ 2*C*m := by
  let W := range (m/(K*N)+1)
  let f (j : ℕ) := S.filter (fun i => x i/U = j)
  have ht : S ⊆ W.biUnion f := by
    intro i hi
    refine mem_biUnion.mpr ⟨x i/U,mem_range.mpr (Nat.lt_succ_of_le ?_),mem_filter.mpr ⟨hi,rfl⟩⟩
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < K*N)).mpr
    apply Nat.le_of_mul_le_mul_right _ hU
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (hx _ hi)
  have hf (j) (_hj : j ∈ W) : (f j).card ≤ C*K := by
    refine hw _ (filter_subset _ _) (j*U) (fun i hi => ?_)
    have he := (mem_filter.mp hi).2
    have hv := (Nat.div_lt_iff_lt_mul hU).mp (Nat.lt_succ_of_le he.le)
    rw [Nat.succ_mul] at hv
    exact ⟨he ▸ Nat.div_mul_le_self (x i) U,hv.le⟩
  have hg := (card_le_card ht).trans (card_biUnion_le_card_mul W f _ hf)
  rw [show W.card = m/(K*N)+1 from card_range _] at hg
  calc
    _ ≤ (m/(K*N)+1)*(C*K)*N := Nat.mul_le_mul_right _ hg
    _ = C*(m/(K*N)*(K*N)+K*N) := by ring
    _ ≤ C*(m+m) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.div_mul_le_self _ _) hm)
    _ = _ := by ring

lemma Points.grid {M X T U V : ℕ} (h : Points m N a b S t x)
    (hc : a.Coprime b) (hm : N^2 ≤ m) (hM : 10 ≤ M) (ht : top m a b ≤ M)
    (hw : Inside S x X U) (hT : T ≤ M)
    (hy : ∀ i ∈ S, t i ≤ T+V ∧ T ≤ t i+V) : Grid S x t a b X T U V M :=
  ⟨h.injective hm hc,hT,hM,fun i hi =>
    ⟨(h i hi).2.2.2,(h.size hi).2.1.trans ht,(h.size hi).2.2.trans ht,
      (hw i hi).1,(hw i hi).2,hy i hi⟩⟩


end

end Steps.Box
