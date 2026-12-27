import Steps.ClassLogs

/-! Integer endpoints and the extra contribution from class j = 1. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

def bonus (m a j : ℕ) := if j = 1 ∧ m ≤ a then m else 0

lemma bonus_sum {m a b : ℕ} (hb : 0 < b) :
    ∑ j ∈ units b, (bonus m a j : ℝ) = if m ≤ a then (m : ℝ) else 0 := by
  by_cases h : m ≤ a
  · simp [bonus,h,one_unit hb]
  simp [bonus,h]

lemma end_lower {m a b j : ℕ} (hj : j ∈ units b) :
    m-1 ≤ endPoint m a b j := by
  obtain ⟨hp,hu,_⟩ := mem_units.mp hj
  exact (Nat.le_div_iff_mul_le hp).mpr
    ((Nat.mul_le_mul_left (m-1) hu).trans (Nat.le_add_left _ _))

lemma end_le {m a b j : ℕ} :
    endPoint m a b j ≤ top m a b := Nat.div_le_self _ _

lemma initial_end {m a b j : ℕ} (hm : 0 < m) (ha : a ≤ b) (hj : j ∈ units b) :
    (endPoint m a b j : ℝ) ≤ (b : ℝ)/j * m := by
  have h : endPoint m a b j * j ≤ b*m := by
    apply (Nat.div_mul_le_self _ _).trans
    unfold top
    rw [mul_comm (m-1), Nat.mul_sub, Nat.mul_one]
    have := Nat.le_mul_of_pos_right b hm
    omega
  have hj' : (0 : ℝ) < j := by exact_mod_cast (mem_units.mp hj).1
  rw [div_mul_eq_mul_div, le_div_iff₀ hj']
  exact_mod_cast h

lemma end_gain {m a b j : ℕ} (hm : 0 < m) (hj : j ∈ units b) :
    (b : ℝ)/j*m + (edge m a j : ℝ) + (bonus m a j : ℝ) ≤
      (endPoint m a b j : ℝ) + m + (b+1) := by
  have hj' := (mem_units.mp hj).1
  have h₀ : edge m a j*j + bonus m a j*j ≤ a + m*j := by
    unfold edge bonus
    split
    · rename_i h
      rw [h.1, Nat.div_one, max_eq_right h.2]
      simp
    rw [zero_mul, add_zero]
    rcases le_total m (a/j) with h | h
    · rw [max_eq_right h]
      exact (Nat.div_mul_le_self _ _).trans (Nat.le_add_right _ _)
    rw [max_eq_left h]
    exact Nat.le_add_left _ _
  have h₁ : a+m*b ≤ endPoint m a b j*j+b+j := by
    have hu := Nat.mod_add_div (top m a b) j
    have hv := Nat.mod_lt (top m a b) hj'
    have ht : top m a b + b = a+m*b := by
      unfold top
      rw [add_assoc, ← Nat.succ_mul, show (m-1).succ = m by omega]
    unfold endPoint
    rw [mul_comm j] at hu
    omega
  have h₂ : b+j ≤ (b+1)*j := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hj') _
  have h : b*m + edge m a j*j + bonus m a j*j ≤
      (endPoint m a b j + m + (b+1))*j := by
    rw [mul_comm b m, add_mul, add_mul]
    omega
  have hu : (0 : ℝ) < j := by exact_mod_cast hj'
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, div_mul_eq_mul_div, div_le_iff₀ hu,
      sub_mul, sub_mul, le_sub_iff_add_le, le_sub_iff_add_le]
  exact_mod_cast h

end Steps.Slope
