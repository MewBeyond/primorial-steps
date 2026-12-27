import Steps.PartialSum

/-! Removing a contracting second scale and rounding to multiples of b. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

lemma drift_gap (b r u : ℕ) {x n : ℕ} (h : x ≤ n) :
    drift b r u n - drift b r u x ≤ (n-x:ℕ) * Real.log n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hx ih =>
    by_cases hn : 0 < n
    · have ht := mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity : (0:ℝ) < n) (by exact_mod_cast Nat.le_succ n :
          (n:ℝ) ≤ (n+1:ℕ))) (Nat.cast_nonneg (α := ℝ) (n-x))
      rw [show n+1-x = n-x+1 by omega, Nat.cast_add (R := ℝ) (n-x) 1, Nat.cast_one]
      linarith only [ih,ht,drift_step b r u n]
    have he : x = 0 := by omega
    have hn' : n = 0 := by omega
    subst x n
    simpa using drift_step b r u 0

lemma rounding {b : ℕ} (hb : 3 ≤ b) (r u n : ℕ) :
    drift b r u n - drift b r u (b*(n/b)) ≤ 2*b * Real.sqrt n := by
  have hx := Nat.mul_div_le n b
  have he : n-b*(n/b) ≤ b := by
    rw [← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt _ (by omega)).le
  apply le_trans (drift_gap b r u hx)
  have hn : Real.log n ≤ 2 * Real.sqrt n := by
    by_cases hp : 0 < n
    · have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt n by positivity)
      rw [Real.log_sqrt (by positivity)] at h
      linarith only [h]
    simp [show n = 0 by omega]
  have h' : ((n-b*(n/b):ℕ):ℝ) ≤ b := by exact_mod_cast he
  exact (mul_le_mul h' hn (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)

noncomputable def dilation (b r u m : ℕ) :=
  drift b r u (b*m) - drift b r u (b*m/(b-1))

lemma shrink {b n : ℕ} (hb : 3 ≤ b) :
    2*(b*(n/b)/(b-1)) ≤ n :=
  (Nat.mul_le_mul_right _ (show 2 ≤ b-1 by omega)).trans
    ((Nat.mul_div_le _ _).trans (Nat.mul_div_le _ _))

lemma root_shrink {x n : ℕ} (h : 2*x ≤ n) :
    Real.sqrt x ≤ 3/4 * Real.sqrt n := by
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hu : 2 * (x:ℝ) ≤ n := by exact_mod_cast h
  linarith only [hu,Nat.cast_nonneg (α := ℝ) x]

lemma transfer_dilation {b r u : ℕ} (hb : 3 ≤ b)
    (h : Surges (drift b r u)) : Surges (dilation b r u) := by
  by_contra hn
  unfold Surges at hn
  push_neg at hn
  obtain ⟨A,hA,ha⟩ := hn
  have hz : drift b r u 0 = 0 := by
    have he (r : ℕ) : primes b r 1 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (mem_primes.mp hp).1.pos.not_ge (mem_primes.mp hp).2.1
    simp [drift,th,he,mass]
  let C : ℝ := 4 * (A + 2*b)
  have hp : 0 < C := by unfold C;positivity
  have hh (n : ℕ) : drift b r u n ≤ C * Real.sqrt n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : 0 < n
      · have heu := shrink (n := n) hb
        have ht := (ih _ (show b*(n/b)/(b-1) < n by omega)).trans
          (mul_le_mul_of_nonneg_left (root_shrink heu) hp.le)
        have he : dilation b r u (n/b) ≤ A * Real.sqrt n := by
          by_cases hx : 0 < n/b
          · exact (ha _ hx).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
              (by exact_mod_cast Nat.div_le_self n b)) hA.le)
          simp [dilation,Nat.eq_zero_of_not_pos hx,mul_nonneg hA.le (Real.sqrt_nonneg (n:ℝ))]
        unfold dilation at he
        unfold C at ht ⊢
        linarith only [ht,he,rounding hb r u n]
      simp [show n = 0 by omega,hz]
  obtain ⟨n,_,he⟩ := h C hp
  exact he.not_ge (hh n)

end Steps.Slope.Race
