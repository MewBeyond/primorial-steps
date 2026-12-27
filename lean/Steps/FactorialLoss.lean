import Steps.EnhancedValues
import Mathlib.Algebra.Polynomial.Div

/-! A factorial controls the product of the nonzero distances to a pivot. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid

lemma distances {s : Finset ℕ} {T a : ℕ} (hs : s ⊆ range T) (ha : a ∈ s) :
    (∏ i ∈ s.erase a, ((i:ℤ)-a).natAbs) ∣ T.factorial^2 := by
  let g (i : ℕ) := (decide (i < a), ((i:ℤ)-a).natAbs-1)
  let f (z : Bool × ℕ) := z.2 + 1
  have h₀ : a < T := mem_range.mp (hs ha)
  have ht : (s.erase a).image g ⊆ univ ×ˢ range T := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hh := mem_range.mp (hs (mem_erase.mp hi).2)
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (by dsimp [g];omega)⟩
  have he : Set.InjOn g ↑(s.erase a) := by
    intro i hi j hj h
    have hx := (mem_erase.mp hi).1
    have hy := (mem_erase.mp hj).1
    simp only [g,Prod.mk.injEq,decide_eq_decide] at h
    omega
  have hd := prod_dvd_prod_of_subset _ _ f ht
  rw [prod_image he,prod_product] at hd
  have hv : (∏ b ∈ (univ : Finset Bool), ∏ i ∈ range T, f (b,i)) = T.factorial^2 := by
    simp [f]
  rw [hv] at hd
  convert hd using 1
  refine prod_congr rfl fun i hi => ?_
  have hh := (mem_erase.mp hi).1
  dsimp [f,g]
  omega

lemma residual {p e d z : ℕ} (hp : p.Prime) (hd : d ≠ 0) (h : p^e ∣ d*z) :
    p^(e-d.factorization p) ∣ z := by
  by_cases hz : z = 0
  · rw [hz];apply dvd_zero
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hd hz),Nat.factorization_mul hd hz,
    Finsupp.add_apply] at h
  exact (hp.pow_dvd_iff_le_factorization hz).mpr (by omega)

end Steps.Factors
