import Steps.BoxMain
import Mathlib.RingTheory.Int.Basic

/-! Natural number interface for a subset of indices in a progression. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V M K : ℕ}

def Grid (S : Finset ℕ) (x t : ℕ → ℕ) (a b X T U V M : ℕ) :=
  Set.InjOn x (S : Set ℕ) ∧ T ≤ M ∧ 10 ≤ M ∧
    ∀ i ∈ S, a + i*b = t i*x i^2 ∧ x i ≤ M ∧ t i ≤ M ∧
      X ≤ x i ∧ x i ≤ X+U ∧ t i ≤ T+V ∧ T ≤ t i+V

lemma Grid.cast (h : Grid S x t a b X T U V M) :
    ∃ u y : ℕ → ℤ, Fits S u y M ∧ Set.InjOn u (S : Set ℕ) ∧
    (∀ i ∈ S, |u i| ≤ (U:ℤ)) ∧ (∀ i ∈ S, |y i| ≤ (V:ℤ)) ∧
    (∀ i ∈ S, equation a b X T (u i) (y i)) ∧
    u = (fun i => (x i:ℤ)-X) ∧ y = (fun i => (t i:ℤ)-T) := by
  refine ⟨fun i => (x i:ℤ)-X,fun i => (t i:ℤ)-T,⟨by exact_mod_cast h.2.2.1,?_⟩,?_,?_,?_,?_,rfl,rfl⟩
  · intro i hi
    obtain ⟨_,hm,hn,hx,_⟩ := h.2.2.2 i hi
    have := h.2.1
    simp only [abs_le]
    omega
  · intro i hi j hj he
    change (x i:ℤ)-X = (x j:ℤ)-X at he
    exact h.1 hi hj (by omega)
  · intro i hi
    obtain ⟨_,_,_,hx,hy,_⟩ := h.2.2.2 i hi
    simp only [abs_le]
    omega
  · intro i hi
    obtain ⟨_,_,_,_,_,hx,hy⟩ := h.2.2.2 i hi
    simp only [abs_le]
    omega
  · intro i hi
    have hr : (a:ℤ)+i*b = (t i:ℤ)*x i^2 := by exact_mod_cast (h.2.2.2 i hi).1
    refine ⟨(i:ℤ),?_⟩
    linear_combination -hr

theorem Grid.eight (h : Grid S x t a b X T U V M) (hc : Nat.Coprime a b)
    (hd : Charges M K) (hb : Nat.factorial 6*U^15 < b)
    (hv : Nat.factorial 8*U^12*V^4 < b^2) : S.card ≤ K*10+11 := by
  obtain ⟨u,y,hm,hu,hx,hy,he,_⟩ := h.cast
  have hi : IsCoprime (b:ℤ) (a:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.symm)
  exact count8 hi hd hm hu hx hy he (by exact_mod_cast hb) (by exact_mod_cast hv)

theorem Grid.ten (h : Grid S x t a b X 0 U V M) (hc : Nat.Coprime a b)
    (hd : Charges M K) (hb : Nat.factorial 6*U^15 < b)
    (hv : Nat.factorial 10*U^21*V^6 < b^4) : S.card ≤ K*10+11 := by
  obtain ⟨u,y,hm,hu,hx,hy,he,_⟩ := h.cast
  have hi : IsCoprime (b:ℤ) (a:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.symm)
  exact count10 hi hd hm hu hx hy he (by exact_mod_cast hb) (by exact_mod_cast hv)


end

end Steps.Box
