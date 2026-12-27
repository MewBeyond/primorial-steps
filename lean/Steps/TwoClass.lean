import Steps.Contract

/-! Transferring either sign in the two-class prime race. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

def PairOfUnits (b r u : ℕ) : Prop :=
  3 ≤ b ∧ units b = {1,b-1} ∧ units b = {r,u} ∧ r ≠ u ∧
    (b-1)*u ≡ r [MOD b] ∧ (b-1)*r ≡ u [MOD b]

lemma PairOfUnits.symm {b r u : ℕ} (h : PairOfUnits b r u) : PairOfUnits b u r := by
  obtain ⟨hb,hh,he,hn,h₁,h₂⟩ := h
  exact ⟨hb,hh,by rw [he,pair_comm],hn.symm,h₂,h₁⟩

lemma PairOfUnits.mem {b r u : ℕ} (h : PairOfUnits b r u) : r ∈ units b := by
  rw [h.2.2.1];simp

theorem three : PairOfUnits 3 1 2 := by unfold PairOfUnits; decide +kernel
theorem four : PairOfUnits 4 1 3 := by unfold PairOfUnits; decide +kernel
theorem six : PairOfUnits 6 1 5 := by unfold PairOfUnits; decide +kernel

lemma swap_prime {b r u : ℕ} (h : PairOfUnits b r u) (x : ℕ) :
    primes b r (b-1) x = primes b u 1 x := by
  have hh : b-1 ∈ units b := by rw [h.2.1];simp
  have hu := (mem_units.mp hh).2.2
  have he := h.2.2.2.2.1
  ext p
  rw [mem_primes,mem_primes,one_mul]
  exact ⟨fun hp => ⟨hp.1,hp.2.1,
    Nat.ModEq.cancel_left_of_coprime hu.symm.gcd_eq_one (hp.2.2.trans he.symm)⟩,
    fun hp => ⟨hp.1,hp.2.1,(hp.2.2.mul_left (b-1)).trans he⟩⟩

lemma two_cost {b r u m : ℕ} (h : PairOfUnits b r u) (hm : 0 < m) :
    logCost (b,r) m = th b r (b*m) + th b u (b*m/(b-1)) := by
  have hb := h.1
  change Real.log (cost m r b : ℝ) = _
  rw [split_log h.mem hm,h.2.1,Finset.sum_pair (by omega : 1 ≠ b-1),
    theta,theta,Nat.div_one,swap_prime h]
  rfl

lemma cost_difference {b r u m : ℕ} (h : PairOfUnits b r u) (hm : 0 < m) :
    logCost (b,r) m - logCost (b,u) m = dilation b r u m := by
  rw [two_cost h hm,two_cost h.symm hm,dilation,drift,drift]
  ring

/-- Input from the two signs of the ordinary prime-counting race. -/
def PrimeRace (b r u : ℕ) : Prop := Surges (fun n => countDiff b r u n * Real.log n)

lemma two_surges {b r u : ℕ} (h : PairOfUnits b r u) (hr : PrimeRace b r u) :
    Surges (fun m => logCost (b,r) m - logCost (b,u) m) := by
  intro A hA
  obtain ⟨n,hn,hh⟩ := transfer_dilation h.1 (transfer_count hr) A hA
  exact ⟨n,hn,hh.trans_eq (cost_difference h hn).symm⟩

theorem two_lead {b r u : ℕ} (h : PairOfUnits b r u) (hr : PrimeRace b r u) (M : ℝ) (N : ℕ) :
    ∃ m ≥ N, StepMargin {b} (b,u) true M m ∧ StepMargin {b} (b,r) false M m := by
  obtain ⟨m,hm,_,hh⟩ := high_arbitrarily (two_surges h hr) M N
  have hi : (b,r) ∈ entries {b} := entered.mpr ⟨mem_singleton_self _,h.mem⟩
  have hz : (b,u) ∈ entries {b} := entered.mpr ⟨mem_singleton_self _,h.symm.mem⟩
  have ht (i : ℕ × ℕ) (he : i ∈ entries {b}) : i = (b,r) ∨ i = (b,u) := by
    rcases i with ⟨d,s⟩
    simp only [entered,mem_singleton] at he
    rcases he with ⟨rfl,he⟩
    rw [h.2.2.1,mem_insert,mem_singleton] at he
    exact he.imp (congrArg (Prod.mk _)) (congrArg (Prod.mk _))
  have hl (k : ℕ) (hk : 2 ≤ k) : k * (M * Real.sqrt m) <
      Real.log (stepAt (b,r) m k : ℝ) - Real.log (stepAt (b,u) m k : ℝ) := by
    rw [step_log hi,step_log hz,add_sub_add_right_eq_sub]
    rw [← mul_sub]
    exact mul_lt_mul_of_pos_left hh (by positivity)
  refine ⟨m,hm,?_,?_⟩
  · intro k hk i he hn
    rw [(ht i he).resolve_right hn,sign,if_pos rfl,one_mul]
    exact hl k hk
  intro k hk i he hn
  rw [(ht i he).resolve_left hn]
  simp only [sign,Bool.false_eq_true,↓reduceIte,neg_one_mul,neg_sub]
  exact hl k hk

end Steps.Slope.Race
