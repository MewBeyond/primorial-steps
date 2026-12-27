import Steps.SieveTail
import Steps.SieveFilter

/-! Filtering by a squarefree common divisor does not increase the large-root error. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b g d e n R : ℕ}

lemma common_term (R : ℕ) (hg : Squarefree g) (a b i : ℕ) :
    indicator (g*a+i*(g*b)) - reduced_cut g R (a+i*b) =
      allowed g (a+i*b) * (indicator (a+i*b) - cut R (a+i*b)) := by
  rw [show g*a+i*(g*b) = g*(a+i*b) by ring,indicator_product hg,reduced_cut,mul_sub]

lemma common_tail (R : ℕ) (ha : 0 < a) (hg : Squarefree g)
    (hr : Box.Rate m N) (ht : top m a b ≤ m^4) :
    |(number m (g*a) (g*b):ℝ) - ∑ i ∈ range m, reduced_cut g R (a+i*b)| ≤
      (largeRoots m R a b).card * Real.sqrt N := by
  rw [number_eq,← sum_sub_distrib]
  simp only [common_term R hg]
  let E := largeRoots m R a b
  have hE : E ⊆ range m := filter_subset _ _
  rw [← sum_subset hE (fun i hi he => by rw [missing ha (mem_range.mp hi) he,mul_zero])]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (i) (hi : i ∈ E) : |allowed g (a+i*b) *
      (indicator (a+i*b)-cut R (a+i*b))| ≤ Real.sqrt N := by
    have hx := (term_le (a:=a) (b:=b) (mem_range.mp (hE hi))).trans ht
    have hn : 0 < a+i*b := by omega
    have hp := (tail_price R hn).trans ((Real.le_sqrt (by positivity) (by positivity)).mpr
      (by exact_mod_cast hr.terms hn hx : ((a+i*b).divisors.card:ℝ)^2 ≤ N))
    rw [abs_mul,abs_of_nonneg (allowed_bounds g _).1]
    exact (mul_le_mul (allowed_bounds g _).2 hp (abs_nonneg _) (by positivity)).trans_eq (one_mul _)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hh


end

end Steps.Sieve
