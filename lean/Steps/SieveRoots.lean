import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Finset.Max

/-! All square divisors are indexed by divisors of one largest square root. -/

namespace Steps.Sieve

open Finset ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b d n R : ℕ}

def roots (n : ℕ) := n.divisors.filter fun d => d^2 ∣ n

lemma root_mem (hn : 0 < n) : d ∈ roots n ↔ d^2 ∣ n := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact Nat.mem_divisors.mpr ⟨(dvd_pow_self _ (by decide : 2 ≠ 0)).trans h,hn.ne'⟩

lemma lcm_square (hn : 0 < n) {x y : ℕ} (hx : x^2 ∣ n) (hy : y^2 ∣ n) :
    (x.lcm y)^2 ∣ n := by
  have ha := (Nat.pos_of_dvd_of_pos hx hn).ne'
  have hb := (Nat.pos_of_dvd_of_pos hy hn).ne'
  have hx' : x ≠ 0 := fun e => ha (by simp [e])
  have hy' : y ≠ 0 := fun e => hb (by simp [e])
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (Nat.lcm_ne_zero hx' hy')) hn.ne').mp
  intro p
  have hu := (Nat.factorization_le_iff_dvd ha hn.ne').mpr hx p
  have hv := (Nat.factorization_le_iff_dvd hb hn.ne').mpr hy p
  simp only [Nat.factorization_pow,Nat.factorization_lcm hx' hy',Finsupp.smul_apply,
    smul_eq_mul,Finsupp.sup_apply] at hu hv ⊢
  rcases le_total (x.factorization p) (y.factorization p) with h|h
  · rwa [sup_eq_right.mpr h]
  rwa [sup_eq_left.mpr h]

lemma largest (hn : 0 < n) :
    ∃ r : ℕ, roots n = r.divisors ∧ (r = 1 ↔ Squarefree n) := by
  have hs : (roots n).Nonempty := ⟨1,(root_mem hn).mpr (by simp)⟩
  let r := (roots n).max' hs
  have hr : r^2 ∣ n := (root_mem hn).mp (max'_mem _ hs)
  have hr' : r ≠ 0 := by
    have := Nat.pos_of_dvd_of_pos hr hn
    intro e
    simp [e] at this
  have he {d : ℕ} : d ∈ roots n ↔ d ∣ r := by
    refine ⟨fun h => ?_,fun h => (root_mem hn).mpr ((pow_dvd_pow_of_dvd h 2).trans hr)⟩
    have hm : r.lcm d ∈ roots n := (root_mem hn).mpr (lcm_square hn hr ((root_mem hn).mp h))
    have hl : r.lcm d ≤ r := le_max' _ _ hm
    have hd := Nat.dvd_lcm_right r d
    have hu := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos
      (Nat.mem_divisors.mp (mem_filter.mp hm).1).1 hn) (Nat.dvd_lcm_left r d)
    rwa [le_antisymm hl hu] at hd
  refine ⟨r,by ext d; simp only [he,Nat.mem_divisors,hr',ne_eq,not_false_eq_true,and_true],?_,?_⟩
  · intro er d hd
    rw [Nat.isUnit_iff,← Nat.dvd_one,← er,← he,root_mem hn,pow_two]
    exact hd
  · exact fun h => Nat.isUnit_iff.mp (h r (by rwa [← pow_two]))


end

end Steps.Sieve
