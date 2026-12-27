import Steps.Tail

/-! Small, one-sided certificates. A false result proves nothing. -/

-- Only definitional reduction is needed, including for the finite tests.
noncomputable section

namespace Steps.Cert

open Nat Finset

noncomputable def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && scan f n

lemma scan_sound {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | h'
    · rw [e]; exact h.1
    · exact ih h.2 i h'

/-- To cover all primes up to r it suffices to meet each integer in [2,r]. -/
def allFactors (r P : ℕ) : Bool :=
  scan (fun i => decide (1 < Nat.gcd (i + 2) P)) (r - 1)

lemma window_cert {m r P : ℕ} (hm : m ≤ r) (hp : 0 < P) (ht : allFactors r P = true) :
    window m ≤ P * 2 ^ (r / 64) := by
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_dvd hp
  apply prod_primes_dvd _ (fun _ t => (mem_filter.mp t).2.prime)
  intro p ht'
  obtain ⟨hmem, hpr⟩ := mem_filter.mp ht'
  have hpm := mem_range.mp hmem
  have hp2 := hpr.two_le
  have h := scan_sound ht (p - 2) (by omega)
  rw [Nat.sub_add_cancel hp2, decide_eq_true_eq] at h
  by_contra hn
  exact h.ne ((hpr.coprime_iff_not_dvd.mpr hn).gcd_eq_one.symm)

/-- Check all powers starting with y. The requested divisors start with x. -/
noncomputable def powers (D h p y x : ℕ) : ℕ → Bool
  | 0 => decide (h < y)
  | f + 1 => decide (h < y) ||
      (decide (D % x = 0) && powers D h p (y * p) (x * p) f)

lemma powers_sound {D h p y x f : ℕ} (hp : 0 < p) (ht : powers D h p y x f = true) :
    ∀ j : ℕ, y * p ^ j ≤ h → x * p ^ j ∣ D := by
  induction f generalizing y x with
  | zero =>
    rw [powers, decide_eq_true_eq] at ht
    intro j hj
    exact (ht.not_ge ((Nat.le_mul_of_pos_right y (Nat.pow_pos hp)).trans hj)).elim
  | succ f ih =>
    rw [powers, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq] at ht
    intro j hj
    obtain ⟨hx, hv⟩ := ht.resolve_left
      (not_lt.mpr ((Nat.le_mul_of_pos_right y (Nat.pow_pos hp)).trans hj))
    cases j with
    | zero => simpa using Nat.dvd_of_mod_eq_zero hx
    | succ j =>
      rw [pow_succ', ← mul_assoc] at hj ⊢
      exact ih hv j hj

def reserveOK (l h t D : ℕ) : Bool :=
  decide (0 < D ∧ h < (t + 1) ^ 2) &&
    scan (fun i =>
      let p := i + 2
      powers D h p (p * p) (if 2 * p ≤ l then p else p * p) 24) (t - 1)

lemma reserve_sound {l h t D m a b S : ℕ} (hm : l ≤ m) (ha : 0 < a)
    (hab : a.Coprime b) (hs : Covers m a b S) (ht : top m a b ≤ h)
    (hv : reserveOK l h t D = true) :
    0 < D ∧ ∀ i < m, a + i * b ∣ S * D := by
  rw [reserveOK, Bool.and_eq_true, decide_eq_true_eq] at hv
  refine ⟨hv.1.1, ?_⟩
  intro i hi
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  have hw (j : ℕ) (hj : p ^ (j + 2) ∣ a + i * b) :
      (if 2 * p ≤ l then p else p * p) * p ^ j ∣ D := by
    have hb := (Nat.le_of_dvd (show 0 < a + i * b by omega) hj).trans ((term_le hi).trans ht)
    have hh : p ^ 2 < (t + 1) ^ 2 :=
      (Nat.pow_le_pow_right hp.pos (show 2 ≤ j + 2 by omega)).trans_lt (hb.trans_lt hv.1.2)
    have hpt : p ≤ t := by
      by_contra! he
      exact hh.not_ge (Nat.pow_le_pow_left he _)
    have hp2 := hp.two_le
    have hh' := scan_sound hv.2 (p - 2) (by omega)
    rw [Nat.sub_add_cancel hp2] at hh'
    apply powers_sound hp.pos hh' j
    rwa [← sq, ← pow_add, add_comm 2]
  cases k with
  | zero => simp
  | succ k =>
    have hpd : p ∣ a + i * b := dvd_trans (dvd_pow_self _ (by omega : k + 1 ≠ 0)) hd
    cases k with
    | zero =>
      rw [pow_one]
      rcases hs i hi p hp hpd with h | h
      · have h' := hw 0 h
        refine dvd_mul_of_dvd_right (dvd_trans ?_ h') _
        split <;> simp
      · exact dvd_mul_of_dvd_left h _
    | succ k =>
      have hh := hw k hd
      split at hh
      · rename_i he
        rw [show p ^ (k + 2) = p * (p * p ^ k) by rw [pow_succ', pow_succ']]
        exact Nat.mul_dvd_mul (hit_small hab hs hi hp hpd (he.trans hm)) hh
      · rw [← sq, ← pow_add, add_comm 2] at hh
        exact dvd_mul_of_dvd_right hh _

end Steps.Cert
