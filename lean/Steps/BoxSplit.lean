import Steps.BoxSmall

/-! The same small-cofactor contribution works for both height ranges. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma split_roots {C : ℕ} (hm : 2 ≤ m) (hn : 0 < N) (hb : 0 < b)
    (hc : a.Coprime b) (hr : Rate m N) (ht : top m a b ≤ m^4)
    (hg : ∀ {S t x}, Points m N a b S t x → (∀ i ∈ S, m < t i*N^3) → S.card*N ≤ C*m) :
    (largeRoots m (m/N) a b).card*N ≤ (1+C)*m := by
  obtain ⟨t,x,h⟩ := select m a b hn
  have hb' : b ≤ top m a b := (Nat.le_mul_of_pos_left b
    (by omega : 0 < m-1)).trans (Nat.le_add_left _ _)
  let E := largeRoots m (m/N) a b
  let test := fun i => t i*N^3 ≤ m
  have h₁ := small (h.sub (filter_subset test E)) (by omega) hn hb hc (hr.tau hb (hb'.trans ht))
    (fun i hi => (mem_filter.mp hi).2)
  have h₂ := hg (h.sub (filter_subset (fun i => ¬ test i) E))
    (fun i hi => lt_of_not_ge (mem_filter.mp hi).2)
  rw [← filter_card_add_filter_neg_card_eq_card (s:=E) test,add_mul,add_mul,one_mul]
  exact Nat.add_le_add h₁ h₂


end

end Steps.Box
