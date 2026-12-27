import Steps.Second

/-! The equality cases for the first difference not dividing its start. -/

namespace Steps

open Nat Finset

def oddScale (m k : ℕ) := (primorial (2 * m) / 2) ^ k

lemma half_pos {m : ℕ} (hm : 2 ≤ m) : 0 < primorial m / 2 := by
  have h := prime_dvd_primorial Nat.prime_two hm
  exact Nat.div_pos (Nat.le_of_dvd (primorial_pos _) h) (by decide)

theorem second_in_window (m k : ℕ) : oddScale m k * 2 ≤ secondWindow m ^ k * 2 := by
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_left ((Nat.div_le_self _ _).trans
    (Nat.le_mul_of_pos_right _ (by positivity))) _

private lemma before_next {m k H q : ℕ} (hm : 6 ≤ m) (hk : 2 ≤ k) (hh : 2 ≤ H)
    (hq : Next (2 * m) q) :
    (primorial H / 2) ^ k ∣ oddScale m k ↔ H < q := by
  have hd := prime_dvd_primorial Nat.prime_two hh
  have hd' := prime_dvd_primorial Nat.prime_two (by omega : 2 ≤ 2 * m)
  have hne := next_iff.mp hq
  constructor
  · intro h
    by_contra! hl
    have hq' := prime_dvd_primorial hq.1 hl
    have hq2 : ¬q ∣ 2 := fun h => (show 2 < q by have := hq.2.1; omega).not_ge
      (Nat.le_of_dvd (by decide) h)
    have hqH : q ∣ primorial H / 2 := by
      have hh' : q ∣ 2 * (primorial H / 2) := by rwa [Nat.mul_div_cancel' hd]
      exact (hq.1.dvd_mul.mp hh').resolve_left hq2
    have hw : q ∣ (primorial (2 * m) / 2) ^ k :=
      dvd_trans (dvd_trans hqH (dvd_pow_self _ (by omega : k ≠ 0))) h
    exact hne.2.1 (dvd_trans (hq.1.dvd_of_dvd_pow hw) (Nat.div_dvd_of_dvd hd'))
  intro hl
  apply pow_dvd_pow_of_dvd
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
  rw [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hd']
  apply prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.prime)
  intro p hp
  obtain ⟨hp, hp'⟩ := mem_filter.mp hp
  have := mem_range.mp hp
  exact hne.2.2 p hp' (by omega)

theorem second_starts {m k N q : ℕ} (hm : 6 ≤ m) (hk : 2 ≤ k) (hq : Next (2 * m) q) :
    OddForm k m N (oddScale m k * 2) ↔
    ∃ a : ℕ, 0 < a ∧ a ≤ m ∧ a.Coprime 2 ∧ N = oddScale m k * a ∧ top m a 2 < q := by
  constructor
  · rintro ⟨a, g, ha, hu, ho, _, hn, hd, _, ht⟩
    have hg : oddScale m k = g := Nat.eq_of_mul_eq_mul_right (by decide) hd
    subst g
    exact ⟨a, ha, hu, ho, hn, (before_next hm hk (by unfold top; omega) hq).mp ht⟩
  · rintro ⟨a, ha, hu, ho, hn, ht⟩
    have hf : Full k (oddScale m k) := full_power (half_pos (by omega))
    exact ⟨a, _, ha, hu, ho, hf.1, hn, rfl, hf,
      (before_next hm hk (by unfold top; omega) hq).mpr ht⟩

lemma second_canonical {k m : ℕ} (hk : 2 ≤ k) (hm : 6 ≤ m) :
    OddForm k m (oddScale m k) (oddScale m k * 2) := by
  obtain ⟨q, hq, _⟩ := next_exists (2 * m)
  apply (second_starts hm hk hq).mpr
  exact ⟨1, by decide, by omega, Nat.coprime_one_left _, (mul_one _).symm,
    by have := hq.2.1; unfold top; omega⟩

end Steps
