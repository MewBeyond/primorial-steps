import Steps.Alternating

/-! Keeping the parity supports separate before any multiplicity is applied. -/

namespace Steps.Pack

open Nat Finset
open scoped Classical

theorem Alternating.support {n d x y : ℕ} {p q : List ℕ}
    (h : Alternating n d p q) (hx : 0 < x) (hxy : x.Coprime y) :
    (form p x y).gcd (form q x y) ≤ (Nat.factorial n) ^ d ∧
    form p x y * form q x y ∣ (∏ i ∈ range (n+1), (x + i * y)) ^ d := by
  let E := (range (n+1)).filter (fun i => i % 2 = 0)
  let O := (range (n+1)).filter (fun i => ¬i % 2 = 0)
  let f := fun i => x + i * y
  let A := E.prod f
  let B := O.prod f
  have he : ∀ i ∈ p, i ∈ E := fun i hi => mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (h.2.2.1 i hi).1),(h.2.2.1 i hi).2⟩
  have ho : ∀ i ∈ q, i ∈ O := fun i hi => mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (h.2.2.2.1 i hi).1),by have := (h.2.2.2.1 i hi).2;omega⟩
  have ha : form p x y ∣ A ^ d := by rw [← h.1];exact form_dvd he x y
  have hb : form q x y ∣ B ^ d := by rw [← h.2.1];exact form_dvd ho x y
  have hp : A * B = ∏ i ∈ range (n+1), f i := Finset.prod_filter_mul_prod_filter_not _ _ _
  refine ⟨?_, by rw [← hp, mul_pow]; exact Nat.mul_dvd_mul ha hb⟩
  have he' : 0 < A := prod_pos (fun i _ => by change 0 < x + i * y; omega)
  have ho' : 0 < B := prod_pos (fun i _ => by change 0 < x + i * y; omega)
  have hdiv (i : ℕ) (hi : i ≤ n) : f i ∣ A.lcm B := by
    have hmem : i ∈ range (n+1) := mem_range.mpr (by omega)
    by_cases h : i % 2 = 0
    · exact dvd_trans (dvd_prod_of_mem f (mem_filter.mpr ⟨hmem, h⟩)) (Nat.dvd_lcm_left A B)
    · exact dvd_trans (dvd_prod_of_mem f (mem_filter.mpr ⟨hmem, h⟩)) (Nat.dvd_lcm_right A B)
  have hl := Nat.lcm_pos he' ho'
  have h := product_budget hxy hx n f (fun _ _ => dvd_refl _) hdiv
  have hsmall : A.gcd B ≤ Nat.factorial n := by
    apply Nat.le_of_mul_le_mul_right _ hl
    rw [Nat.gcd_mul_lcm, hp]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) hl) h
  have hg := Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ (form q x y)) ha)
    (dvd_trans (Nat.gcd_dvd_right (form p x y) _) hb)
  rw [Nat.pow_gcd_pow] at hg
  exact (Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ he')) hg).trans
    (Nat.pow_le_pow_left hsmall _)

end Steps.Pack
