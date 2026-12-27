import Steps.DistinctSteps

/-! The one-sided comparison of prime counts and weighted prime sums. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

/-- Arbitrarily large positive deviations in units of the square root. -/
def Surges (f : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ n : ℕ, 0 < n ∧ A * Real.sqrt n < f n

lemma fixed_prefix (f : ℕ → ℝ) (R : ℕ) (A : ℝ) :
    ∃ C : ℝ, A ≤ C ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → n < R → f n ≤ C * Real.sqrt n := by
  let S := ∑ n ∈ range R, |f n|
  have hs : 0 ≤ S := sum_nonneg fun i _ => abs_nonneg _
  let C := S + |A| + 1
  have hp : 0 < C := by unfold C;positivity
  refine ⟨C,by unfold C;linarith [le_abs_self A],hp,?_⟩
  intro n hn hr
  have hu := le_trans (le_abs_self (f n)) (single_le_sum
    (f := fun i => |f i|) (fun i _ => abs_nonneg _) (mem_range.mpr hr))
  have ht : f n ≤ C := hu.trans (by change S ≤ C;unfold C;linarith [abs_nonneg A])
  exact ht.trans (le_mul_of_one_le_right hp.le ((Real.le_sqrt (by norm_num)
    (by positivity)).mpr (by norm_num;exact_mod_cast (show 1 ≤ n by omega))))

lemma high_arbitrarily {f : ℕ → ℝ} (h : Surges f) (A : ℝ) (M : ℕ) :
    ∃ n ≥ M, 0 < n ∧ A * Real.sqrt n < f n := by
  obtain ⟨C,hC,hp,hf⟩ := fixed_prefix f M A
  obtain ⟨n,hn,he⟩ := h C hp
  exact ⟨n,le_of_not_gt (fun h' => he.not_ge (hf n hn h')),hn,
    (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)).trans_lt he⟩

noncomputable def pc (b r n : ℕ) : ℝ := (primes b r 1 n).card
noncomputable def th (b r n : ℕ) := mass (primes b r 1 n)
noncomputable def drift (b r u n : ℕ) := th b r n - th b u n
noncomputable def countDiff (b r u n : ℕ) := pc b r n - pc b u n
noncomputable def remainder (b r u n : ℕ) :=
  countDiff b r u n * Real.log n - drift b r u n

lemma add_prime (b r n : ℕ) :
    th b r (n+1) - th b r n = (pc b r (n+1) - pc b r n) * Real.log (n+1:ℕ) ∧
    0 ≤ th b r (n+1) - th b r n ∧
    th b r (n+1) - th b r n ≤ Real.log (n+1:ℕ) := by
  have hx := Real.log_natCast_nonneg (n+1)
  unfold th pc
  by_cases he : (n+1).Prime ∧ 1*(n+1) ≡ r [MOD b]
  · have hn : n+1 ∉ primes b r 1 n := fun h => (Nat.not_succ_le_self n) (mem_primes.mp h).2.1
    have h₁ : primes b r 1 (n+1) = insert (n+1) (primes b r 1 n) := by
      ext p
      rw [mem_primes,mem_insert,mem_primes]
      by_cases hp : p = n+1
      · subst p; exact ⟨fun _ => .inl rfl,fun _ => ⟨he.1,le_rfl,he.2⟩⟩
      simp only [hp,false_or,show (p ≤ n+1) = (p ≤ n) from propext (by omega)]
    rw [h₁,mass,mass,sum_insert hn,card_insert_of_notMem hn,add_sub_cancel_right]
    rw [Nat.cast_add (R := ℝ) ((primes b r 1 n).card) 1,Nat.cast_one,add_sub_cancel_left,one_mul]
    exact ⟨rfl,hx,le_rfl⟩
  have h₁ : primes b r 1 (n+1) = primes b r 1 n := by
    ext p
    rw [mem_primes,mem_primes]
    by_cases hp : p = n+1
    · subst p; exact ⟨fun h => (he ⟨h.1,h.2.2⟩).elim,fun h => (he ⟨h.1,h.2.2⟩).elim⟩
    rw [show (p ≤ n+1) = (p ≤ n) from propext (by omega)]
  rw [h₁,sub_self,sub_self,zero_mul]
  exact ⟨rfl,le_rfl,hx⟩

lemma remainder_step (b r u n : ℕ) :
    remainder b r u (n+1) - remainder b r u n =
      countDiff b r u n * (Real.log (n+1:ℕ) - Real.log n) := by
  unfold remainder countDiff drift
  linarith only [(add_prime b r n).1,(add_prime b u n).1]

lemma drift_step (b r u n : ℕ) :
    drift b r u (n+1) - drift b r u n ≤ Real.log (n+1:ℕ) := by
  unfold drift
  linarith only [(add_prime b r n).2.2,(add_prime b u n).2.1]

end Steps.Slope.Race
