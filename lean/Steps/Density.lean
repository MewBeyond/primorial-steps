import Steps.Finite

/-! Counting all distinct prime divisors directly from the common multiple. -/

namespace Steps

open Nat Finset

def allPrimes (m a b : ℕ) : Finset ℕ := (∏ i ∈ range m, (a + i*b)).primeFactors

lemma term_prime {m a b i p : ℕ} (ha : 0 < a) (hi : i < m) (hp : p.Prime)
    (hd : p ∣ a+i*b) : p ∈ allPrimes m a b := by
  have h : 0 < ∏ i ∈ range m, (a + i*b) := prod_pos (fun i _ => by omega)
  exact Nat.mem_primeFactors.mpr
    ⟨hp, dvd_trans hd (dvd_prod_of_mem (fun i => a+i*b) (mem_range.mpr hi)), h.ne'⟩

lemma prime_of_all {m a b p : ℕ} (h : p ∈ allPrimes m a b) : p.Prime :=
  Nat.prime_of_mem_primeFactors h

/-- No loss from rounding the slope of the chord. -/
theorem power_chord {m a b M : ℕ} (hm : 2 ≤ m) (ha : 0 < a) (hab : a.Coprime b)
    (hM : 0 < M) (hd : ∀ i < m, a+i*b ∣ M) :
    top m a b ^ (m-1) ≤ (m-1) ^ (m-1) * M := by
  let n := m-1
  let H := top m a b
  have hn : 0 < n := by unfold n; omega
  have ht (i : ℕ) (hi : i ≤ n) : i*H ≤ n*(a+i*b) := by
    calc
      _ = i*a + n*(i*b) := by unfold H top n; ring
      _ ≤ _ := by rw [mul_add n a]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _
  have he : n + 1 = m := by unfold n; omega
  have hp := product_budget hab ha n (fun i => a+i*b) (fun _ _ => dvd_refl _)
    (fun i hi => hd i (by omega))
  have hu := Nat.le_of_dvd (Nat.mul_pos n.factorial_pos hM) hp
  rw [prod_range_succ'] at hu
  apply Nat.le_of_mul_le_mul_left _ n.factorial_pos
  calc
    _ = ∏ i ∈ range n, ((i+1)*H) := by
      rw [Nat.factorial_eq_prod_range_add_one,prod_mul_distrib,prod_const,card_range]
    _ ≤ ∏ i ∈ range n, (n*(a+(i+1)*b)) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => ht _ (mem_range.mp hi))
    _ = n^n * ∏ i ∈ range n, (a+(i+1)*b) := by rw [prod_mul_distrib,prod_const,card_range]
    _ ≤ n^n * (n.factorial*M) := Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_right _ (by simpa using ha)).trans hu)
    _ = _ := by unfold n; ring

theorem distinct_budget {m a b : ℕ} (hm : 2 ≤ m) (ha : 0 < a) (hab : a.Coprime b) :
    top m a b ^ (m-1) ≤ (m-1) ^ (m-1) * top m a b ^ (allPrimes m a b).card := by
  let H := top m a b
  let M := ∏ p ∈ allPrimes m a b, p ^ Nat.log p H
  have hh : 0 < H := by unfold H top; omega
  have hm' : 0 < M := prod_pos fun p hp => Nat.pow_pos (prime_of_all hp).pos
  have hM : M ≤ H^(allPrimes m a b).card := by
    refine le_trans (prod_le_prod (g := fun _ => H) (fun _ _ => Nat.zero_le _)
      (fun p _ => Nat.pow_log_le_self p hh.ne')) ?_
    rw [prod_const]
  refine (power_chord hm ha hab hm' ?_).trans (Nat.mul_le_mul_left _ hM)
  intro i hi
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hv
  by_cases he : e = 0
  · simp [he]
  have hw := term_prime ha hi hp (dvd_trans (dvd_pow_self p he) hv)
  have hl := Nat.le_log_of_pow_le hp.one_lt
    ((Nat.le_of_dvd (by omega : 0 < a+i*b) hv).trans (term_le hi))
  exact dvd_trans (pow_dvd_pow _ hl) (dvd_prod_of_mem (fun p => p ^ Nat.log p H) hw)

/-- At quadratic height at least half the number of terms in distinct primes
    is necessary. -/
theorem many_primes {m a b : ℕ} (hm : 2 ≤ m) (ha : 0 < a) (hab : a.Coprime b)
    (ht : m^2 ≤ top m a b) : m ≤ 2*(allPrimes m a b).card := by
  let n := m-1
  let H := top m a b
  let r := (allPrimes m a b).card
  have hn : 0 < n := by unfold n; omega
  have hh : 0 < H := by unfold H top; omega
  have hu := distinct_budget hm ha hab
  change H^n ≤ n^n * H^r at hu
  by_contra! h
  have hr : 2*r ≤ n := by unfold r n; omega
  have hw : n^2 < H := (Nat.pow_lt_pow_left (show n < m by unfold n; omega)
    (by decide : 2 ≠ 0)).trans_le ht
  have hq := Nat.pow_le_pow_left hu 2
  rw [mul_pow, ← pow_mul H r, mul_comm r, ← pow_mul n n, mul_comm n 2, pow_mul n 2 n,
    pow_two (H^n)] at hq
  have hl := Nat.pow_le_pow_right hh hr
  exact hq.not_gt ((Nat.mul_le_mul_left ((n^2)^n) hl).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hw hn.ne') (Nat.pow_pos hh)))

end Steps
