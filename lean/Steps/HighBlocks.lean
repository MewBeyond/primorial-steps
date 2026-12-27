import Steps.ProductSize

/-! A block of polynomially bounded values, with control at both ends. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid

lemma not_small {F : ℤ[X]} {x : ℕ} (h : F.divX.eval (x:ℤ) ≠ 0) :
    x ≤ (F.eval (x:ℤ)).natAbs + (F.coeff 0).natAbs := by
  have he := horner F x
  have hm : x ≤ ((x:ℤ)*F.divX.eval (x:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right x (Int.natAbs_pos.mpr h)
  rw [show (x:ℤ)*F.divX.eval (x:ℤ) = F.eval (x:ℤ)-F.coeff 0 by omega] at hm
  omega

lemma high_interval {F : ℤ[X]} (hf : 0 < F.natDegree) :
    ∃ E : ℕ, ∀ᶠ T : ℕ in atTop, ∃ x : ℤ, ∀ i ∈ range T,
      T^(2*F.natDegree+3) ≤ (F.eval (x+i)).natAbs ∧ (F.eval (x+i)).natAbs ≤ T^E := by
  obtain ⟨s,hs⟩ := sign_stable _ (higher hf)
  obtain ⟨e,he⟩ := power_bound F
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hs.and he)
  let a := 2*F.natDegree+3
  refine ⟨(a+2)*e,?_⟩
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (F.coeff 0).natAbs,
    eventually_ge_atTop 2] with T ht hc ht'
  refine ⟨↑(T^(a+1)),fun i hi => ?_⟩
  have h' := mem_range.mp hi
  let y := T^(a+1)+i
  have hl : T ≤ T^a := Nat.le_pow (by unfold a;omega)
  have hu : 2*T^a ≤ T^(a+1) := by rw [pow_succ' T a];exact Nat.mul_le_mul_right _ ht'
  have hy : T ≤ y := by unfold y;omega
  have hb : y ≤ T^(a+2) := by
    have hh : 2*T^(a+1) ≤ T^(a+2) := by rw [pow_succ' T (a+1)];exact Nat.mul_le_mul_right _ ht'
    unfold y
    omega
  obtain ⟨h₁,h₂⟩ := hm y (ht.trans hy)
  have hh := not_small (F := F) (x := y) (right_ne_zero_of_mul (by omega : s*F.divX.eval (y:ℤ) ≠ 0))
  rw [← Nat.cast_add,pow_mul T (a+2)]
  refine ⟨?_,h₂.trans (Nat.pow_le_pow_left hb _)⟩
  change T^a ≤ (F.eval (y:ℤ)).natAbs
  unfold y at *
  omega

end Steps.Factors
