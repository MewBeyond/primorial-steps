import Steps.CompositeRates

/-! Clearing harmonic sums and reducing at a prime with a single multiple. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


def den (q : ℕ) := ∏ i ∈ range q, (i+1)
def cof (q i : ℕ) := ∏ j ∈ (range q).erase i, (j+1)
def num (q n : ℕ) := ∑ i ∈ range n, cof q i

lemma num_real {n q : ℕ} (h : n ≤ q) :
    (num q n : ℝ) = (den q : ℝ) * harm n := by
  rw [num,harm,Nat.cast_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have he : (i+1)*cof q i = den q :=
    Finset.mul_prod_erase (range q) (fun j => j+1) (mem_range.mpr ((mem_range.mp hi).trans_le h))
  rw [← he,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

lemma cof_unit {l q : ℕ} (hl : l.Prime) (hh : q < 2*l) :
    l.Coprime (cof q (l-1)) := by
  apply Nat.Coprime.prod_right
  intro i hi
  obtain ⟨hne,hi⟩ := mem_erase.mp hi
  have hu := mem_range.mp hi
  apply hl.coprime_iff_not_dvd.mpr
  intro h
  have := Nat.eq_of_dvd_of_lt_two_mul (by omega : i+1 ≠ 0) h (by omega)
  omega

lemma cof_other {l q i : ℕ} (hl : 0 < l) (hh : l ≤ q) (hi : i ≠ l-1) :
    l ∣ cof q i := by
  have hm : l-1 ∈ (range q).erase i := mem_erase.mpr ⟨Ne.symm hi, mem_range.mpr (by omega)⟩
  have h := Finset.dvd_prod_of_mem (fun j => j+1) hm
  simp only [Nat.sub_add_cancel (show 1 ≤ l from hl)] at h
  exact h

lemma den_dvd {l q : ℕ} (hl : 0 < l) (hh : l ≤ q) : den q ≡ 0 [MOD l] := by
  have hm : l-1 ∈ range q := mem_range.mpr (by omega)
  have h := Finset.dvd_prod_of_mem (fun j => j+1) hm
  simp only [Nat.sub_add_cancel (show 1 ≤ l from hl)] at h
  exact Nat.modEq_zero_iff_dvd.mpr h

lemma num_low {l q n : ℕ} (hl : 0 < l) (hh : l ≤ q) (hn : n < l) :
    num q n ≡ 0 [MOD l] := by
  apply Nat.modEq_zero_iff_dvd.mpr
  apply Finset.dvd_sum
  intro i hi
  have := mem_range.mp hi
  exact cof_other hl hh (by omega)

lemma num_high {l q n : ℕ} (hl : 0 < l) (hh : l ≤ q) (hn : l ≤ n) :
    num q n ≡ cof q (l-1) [MOD l] := by
  have hm : l-1 ∈ range n := mem_range.mpr (by omega)
  have hx : (∑ i ∈ (range n).erase (l-1),cof q i) ≡ 0 [MOD l] :=
    Nat.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun i hi =>
      cof_other hl hh (mem_erase.mp hi).1)
  simpa only [sum_erase_add _ (cof q) hm,zero_add,num] using hx.add_right (cof q (l-1))

end Steps.Slope
