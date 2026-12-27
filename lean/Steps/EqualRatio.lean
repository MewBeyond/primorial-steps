import Steps.RateFactors

/-! If two totient ratios agree the reciprocal sums are strictly nested. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

lemma same_support {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a * b.totient = b * a.totient) : a.primeFactors = b.primeFactors := by
  have he : MatchRatio a.primeFactors b.primeFactors := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb)
    calc
      _ = a * (b * ∏ i ∈ b.primeFactors,(i-1)) * (∏ i ∈ a.primeFactors,i) := by ring
      _ = (a * b.totient)*(∏ i ∈ b.primeFactors,i)*(∏ i ∈ a.primeFactors,i) := by
        rw [← Nat.totient_mul_prod_primeFactors];ring
      _ = b * (a * ∏ i ∈ a.primeFactors,(i-1)) * (∏ i ∈ b.primeFactors,i) := by
        rw [h,← Nat.totient_mul_prod_primeFactors];ring
      _ = _ := by ring
  exact he.ext (fun _ h => prime_of_mem_primeFactors h)
    (fun _ h => prime_of_mem_primeFactors h) (a+b)
    (fun _ h => (le_of_mem_primeFactors h).trans (Nat.le_add_right _ _))
    (fun _ h => (le_of_mem_primeFactors h).trans (Nat.le_add_left _ _))

lemma lift_unit {a b i : ℕ} (hb : 0 < b) (he : a.primeFactors = b.primeFactors)
    (hi : i.Coprime a) : i.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp hpi hpb
  have hv : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpb,hb.ne'⟩
  rw [← he] at hv
  exact hp.coprime_iff_not_dvd.mp (hi.coprime_dvd_left hpi) (dvd_of_mem_primeFactors hv)

lemma nested_weight {a b : ℕ} (hab : a < b) (he : a.primeFactors = b.primeFactors) :
    weightSum a a < weightSum b b := by
  have hb : 0 < b := by omega
  have hs : sift a a ⊆ sift b b := by
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := in_sift.mp hi
    exact in_sift.mpr ⟨h₁,h₂.trans hab.le,lift_unit hb he h₃⟩
  have hu : (sift b b \ sift a a).Nonempty := by
    refine ⟨a+1,mem_sdiff.mpr ⟨in_sift.mpr ⟨by omega,hab,lift_unit hb he ?_⟩,?_⟩⟩
    · exact Nat.coprime_self_add_left.mpr (coprime_one_left _)
    intro h
    exact (Nat.lt_irrefl _) (in_sift.mp h).2.1
  unfold weightSum
  rw [← sum_sdiff hs]
  apply lt_add_of_pos_left
  apply Finset.sum_pos _ hu
  intro i hi
  have hi' := (in_sift.mp (mem_sdiff.mp hi).1).1
  positivity

lemma equal_cross_excluded {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (h : a * b.totient = b * a.totient) : rate a < rate b := by
  have hb : 0 < b := by omega
  have hs (u : ℕ) : size u u = (u.totient:ℝ) := by
    rw [size,← units_card];rfl
  have ht := nested_weight hab (same_support ha hb h)
  have he : (a:ℝ) * b.totient = (b:ℝ) * a.totient := by exact_mod_cast h
  have hp : (0:ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha
  have hq : (0:ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  rw [← mean_self,← mean_self,mean,mean,hs,hs,div_lt_div_iff₀ hp hq]
  rw [mul_right_comm (a:ℝ),mul_right_comm (b:ℝ),he]
  exact mul_lt_mul_of_pos_left ht (by positivity)

end Steps.Slope
