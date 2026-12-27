import Steps.BoxData
import Steps.BoxLabels

/-! Count all small cofactors without a loss proportional to the height. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {m N a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma small (h : Points m N a b S t x) (hm : 0 < m) (hn : 0 < N)
    (hb : 0 < b) (hc : a.Coprime b) (hd : b.divisors.card ≤ N)
    (hl : ∀ i ∈ S, t i*N^3 ≤ m) : S.card*N ≤ m := by
  let f (i : ℕ) := (t i-1,key a b (t i) (x i),i*N/m)
  let Y := range (m/N^3) ×ˢ b.divisors ×ˢ range N
  have hmap : Set.MapsTo f (↑S) (↑Y) := by
    intro i hi
    obtain ⟨hi',ht,_,_⟩ := h _ hi
    have hu := (Nat.le_div_iff_mul_le (Nat.pow_pos hn)).mpr (hl _ hi)
    refine mem_product.mpr ⟨mem_range.mpr (show t i-1 < m/N^3 by omega),
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hb.ne'⟩,mem_range.mpr ?_⟩⟩
    exact (Nat.div_lt_iff_lt_mul hm).mpr
      ((Nat.mul_lt_mul_of_pos_right hi' hn).trans_eq (mul_comm m N))
  have hinj : Set.InjOn f (↑S) := by
    intro i hi j hj he
    obtain ⟨_,hti,hx,hi'⟩ := h _ hi
    obtain ⟨_,htj,hy,hj'⟩ := h _ hj
    have ht : t i = t j := by
      have hv : t i-1 = t j-1 := congrArg Prod.fst he
      omega
    have hk : key a b (t i) (x i) = key a b (t j) (x j) := congrArg (fun z => z.2.1) he
    rw [← ht] at hj' hk
    exact unique_label hm hb hc hti hi' hj' hx hy hk (congrArg (fun z => z.2.2) he)
  have hv := card_le_card_of_injOn f hmap hinj
  simp only [Y,card_product,card_range] at hv
  calc
    _ ≤ m/N^3*(b.divisors.card*N)*N := Nat.mul_le_mul_right N hv
    _ ≤ m/N^3*(N*N)*N := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd))
    _ = m/N^3*N^3 := by ring
    _ ≤ _ := Nat.div_mul_le_self _ _


end

end Steps.Box
