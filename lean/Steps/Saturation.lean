import Steps.Shapes

/-! A finite test over the order of fullness for any prescribed shape. -/

namespace Steps

open Nat Finset

def support (m a b : ℕ) := rad (∏ i ∈ range m, (a + i * b))

lemma support_pos (m a b : ℕ) : 0 < support m a b := rad_pos _

theorem weight_dvd_support {a : ℕ} (ha : 0 < a) (k m b : ℕ) :
    weight k m a b ∣ support m a b := by
  have hp : 0 < ∏ i ∈ range m, (a + i * b) := prod_pos (fun _ _ => by omega)
  apply prod_primes_dvd _ (fun _ h => (mem_filter.mp h).2.1.prime)
  intro p h
  obtain ⟨hpr, i, hi, hd, _⟩ := (mem_filter.mp h).2
  unfold support rad
  exact dvd_prod_of_mem (fun p : ℕ => p) (by
    exact Nat.mem_primeFactors.mpr
      ⟨hpr, dvd_trans hd (dvd_prod_of_mem _ (mem_range.mpr hi)), hp.ne'⟩)

theorem saturated {m a b k : ℕ} (ha : 0 < a) (ht : top m a b < 2 ^ k) :
    weight k m a b = support m a b := by
  refine Nat.dvd_antisymm (weight_dvd_support ha _ _ _) ?_
  apply prod_primes_dvd _ (fun _ h => (Nat.prime_of_mem_primeFactors h).prime)
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  obtain ⟨i, hi, hd⟩ := (h.prime.dvd_finset_prod_iff _).mp (Nat.dvd_of_mem_primeFactors hp)
  apply forced ha (mem_range.mp hi) h hd
  intro ht'
  have hl := (Nat.le_of_dvd (show 0 < a + i * b by omega) ht').trans
    (term_le (mem_range.mp hi))
  exact ht.not_ge ((Nat.pow_le_pow_left h.two_le _).trans hl)

private lemma growth (w n : ℕ) : (n + 1) * w ^ n ≤ (w + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (n + 1) * w ^ n * w + w ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ (w + 1) ^ (n + 1) * w + (w + 1) ^ (n + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [← Nat.mul_succ, pow_succ (w + 1) (n + 1)]

/-- Requiring every order forces the entire prime support to be at least P(m). -/
theorem support_necessary {m a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ k : ℕ, 2 ≤ k → primorial m ^ k ≤ weight k m a b ^ k * b) :
    primorial m ≤ support m a b := by
  by_contra! hbad
  let w := support m a b
  let n := b * w
  have hw : 0 < w := support_pos _ _ _
  have hn : 0 < n := Nat.mul_pos hb hw
  have hl := Nat.le_of_dvd hw (weight_dvd_support ha (n + 1) m b)
  have hh := (h (n + 1) (by omega)).trans (Nat.mul_le_mul_right b (Nat.pow_le_pow_left hl _))
  exact hh.not_gt (calc
    _ = n * w ^ n := by rw [pow_succ]; dsimp [n]; ring
    _ < (n + 1) * w ^ n := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hw)
    _ ≤ (w + 1) ^ (n + 1) := growth w n
    _ ≤ _ := Nat.pow_le_pow_left hbad _)

/-- Only one additional comparison is needed after all k with 2^k ≤ H. -/
def OrderTest (m a b : ℕ) : Prop :=
  primorial m ≤ support m a b ∧
  ∀ k : ℕ, 2 ≤ k → 2 ^ k ≤ top m a b → primorial m ^ k ≤ weight k m a b ^ k * b

theorem order_test_iff {m a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    OrderTest m a b ↔ (∀ k : ℕ, 2 ≤ k → primorial m ^ k ≤ weight k m a b ^ k * b) := by
  refine ⟨?_, fun h => ⟨support_necessary ha hb h, fun k hk _ => h k hk⟩⟩
  intro h k hk
  rcases le_or_gt (2 ^ k) (top m a b) with ht | ht
  · exact h.2 _ hk ht
  rw [saturated ha ht]
  exact (Nat.pow_le_pow_left h.1 _).trans (Nat.le_mul_of_pos_right _ hb)

end Steps
