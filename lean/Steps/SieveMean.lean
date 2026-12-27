import Steps.SieveLevel
import Steps.UnitNumber

/-! Partition the squarefree integers coprime to the modulus by their positive representatives. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}

open Slope

def reduced (X b : ℕ) := ((Icc 1 X).filter fun n => n.Coprime b ∧ Squarefree n).card

def average (X b : ℕ) : ℝ := (reduced X b:ℝ)/b.totient

lemma sum_classes (X : ℕ) (hb : 0 < b) :
    reduced X b = ∑ a ∈ units b, below X a b := by
  have he : (Icc 1 X).filter (fun n => n.Coprime b ∧ Squarefree n) =
      (units b).biUnion (fun a => belowSet X a b) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn,hc,hf⟩ := mem_filter.mp hn
      obtain ⟨a,ha,h,_,he⟩ := positive_rep hb (mem_Icc.mp hn).1
      have hu : a.Coprime b := he.gcd_eq.trans hc.gcd_eq_one
      exact mem_biUnion.mpr ⟨a,mem_units.mpr ⟨ha,h,hu⟩,mem_filter.mpr ⟨hn,he.symm,hf⟩⟩
    intro hn
    obtain ⟨a,ha,hn⟩ := mem_biUnion.mp hn
    obtain ⟨hn,he,hf⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,he.gcd_eq.trans (mem_units.mp ha).2.2.gcd_eq_one,hf⟩
  rw [reduced,he]
  refine card_biUnion ?_
  intro i hi j hj hij
  refine disjoint_left.mpr (fun n hn hn' => hij ?_)
  exact eq_unit hi hj ((mem_filter.mp hn).2.1.symm.trans (mem_filter.mp hn').2.1)

lemma mean_error {M E : ℝ} (hb : 0 < b)
    (h : ∀ a ∈ units b, |(below X a b:ℝ)-M| ≤ E) : |average X b - M| ≤ E := by
  have hu : (0:ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  have hv := (abs_sum_le_sum_abs (fun a => (below X a b:ℝ)-M) (units b)).trans (sum_le_sum h)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,units_card,
    ← Nat.cast_sum,← sum_classes X hb] at hv
  rw [average,div_sub' hu.ne',abs_div,abs_of_pos hu]
  exact (div_le_iff₀ hu).mpr (hv.trans_eq (mul_comm _ _))


end

end Steps.Sieve
