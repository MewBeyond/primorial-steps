import Steps.SieveDensity
import Steps.BoxAbove
import Mathlib.Data.Real.Sqrt

/-! Only the large-root indices contribute a truncation error. One divisor count per such index suffices. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b d n R : ℕ}

def number (m a b : ℕ) := ((range m).filter fun i => Squarefree (a+i*b)).card

lemma number_eq (m a b : ℕ) : (number m a b:ℝ) = ∑ i ∈ range m, indicator (a+i*b) := by
  unfold number indicator
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma missing (ha : 0 < a) {i : ℕ} (hi : i < m) (he : i ∉ largeRoots m R a b) :
    indicator (a+i*b) - cut R (a+i*b) = 0 := by
  have hn : 0 < a+i*b := by omega
  rw [remainder_eq R hn]
  have hs : remaining R (a+i*b) = ∅ := by
    refine eq_empty_of_forall_notMem (fun d hd => he ?_)
    obtain ⟨hd,hR⟩ := mem_filter.mp hd
    obtain ⟨t,ht⟩ := (root_mem hn).mp hd
    exact mem_filter.mpr ⟨mem_range.mpr hi,t,d,Nat.pos_of_mul_pos_left (ht ▸ hn),
      hR,ht.trans (mul_comm _ _)⟩
  rw [hs,sum_empty]

lemma total_tail (R : ℕ) (ha : 0 < a) (hr : Box.Rate m N) (ht : top m a b ≤ m^4) :
    |(number m a b:ℝ) - ∑ i ∈ range m, cut R (a+i*b)| ≤
      (largeRoots m R a b).card * Real.sqrt N := by
  rw [number_eq,← sum_sub_distrib]
  let E := largeRoots m R a b
  have hE : E ⊆ range m := filter_subset _ _
  rw [← sum_subset hE (fun i hi he => missing ha (mem_range.mp hi) he)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (i) (hi : i ∈ E) : |indicator (a+i*b)-cut R (a+i*b)| ≤ Real.sqrt N := by
    have hx := (term_le (a:=a) (b:=b) (mem_range.mp (hE hi))).trans ht
    have hn : 0 < a+i*b := by omega
    exact (tail_price R hn).trans ((Real.le_sqrt (by positivity) (by positivity)).mpr
      (by exact_mod_cast hr.terms hn hx))
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hh


end

end Steps.Sieve
