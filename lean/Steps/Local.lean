import Steps.Primorial

/-! Recover the common factor and classify all dilated intervals, from length four. -/

namespace Steps

open Finset Nat

/-- The first two terms already force the common factor to be full. -/
theorem full_factor {k m g a b : ℕ} (hm : 2 ≤ m) (hg : 0 < g)
    (hab : a.Coprime b) (hf : ∀ i < m, Full k (g * (a + i * b))) :
    Full k g := by
  refine ⟨hg, ?_⟩
  intro p hp hpg
  have aux (i : ℕ) (hi : i < m) (hn : ¬p ∣ a + i * b) : p ^ k ∣ g :=
    ((hp.coprime_iff_not_dvd.mpr hn).pow_left k).dvd_of_dvd_mul_right
      ((hf i hi).2 _ hp (dvd_mul_of_dvd_left hpg _))
  by_cases ha : p ∣ a
  · apply aux 1 (by omega)
    rw [one_mul, ← Nat.dvd_add_iff_right ha]
    exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left ha hab))
  · exact aux 0 (by omega) (by simpa using ha)

lemma full_rad {k g : ℕ} (h : Full k g) : rad g ^ k ∣ g := by
  apply power_product (fun _ hp => prime_of_mem_primeFactors hp)
  exact fun p hp => h.2 p (prime_of_mem_primeFactors hp) (dvd_of_mem_primeFactors hp)

lemma full_cover {k m g a b : ℕ} (hk : 2 ≤ k) (hg : 0 < g)
    (hf : ∀ i < m, Full k (g * (a + i * b))) : Covers m a b (rad g) := by
  intro i hi p hp hd
  by_cases h : p ∣ g
  · exact Or.inr (dvd_prod_of_mem (fun p => p)
      (show p ∈ g.primeFactors from mem_primeFactors.mpr ⟨hp, h, hg.ne'⟩))
  · have ht := ((hp.coprime_iff_not_dvd.mpr h).pow_left k).dvd_of_dvd_mul_left
      ((hf i hi).2 _ hp (dvd_mul_of_dvd_right hd _))
    exact Or.inl (Nat.pow_dvd_of_le_of_pow_dvd hk ht)

lemma prime_simple (p : ℕ) (hp : p.Prime) : ¬ p ^ 2 ∣ p := by
  intro h
  have h' : p ^ 2 ∣ p ^ 1 := by simpa using h
  exact (by decide : ¬ (2 : ℕ) ≤ 1) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h')

/-- A prime occurs to order one somewhere even if it also occurs at other indices. -/
theorem simple_slot {m a p : ℕ} (hm : 4 ≤ m) (ha : a ≤ m) (hp : p.Prime)
    (ht : p ≤ a + m - 1) : ∃ i < m, p ∣ a + i ∧ ¬p ^ 2 ∣ a + i := by
  rcases le_or_gt a p with h | h
  · refine ⟨p - a, by omega, ?_⟩
    rw [Nat.add_sub_of_le h]
    exact ⟨dvd_refl _, prime_simple p hp⟩
  let i := (p - a % p) % p
  have hi : i < p := Nat.mod_lt _ hp.pos
  have hd : p ∣ a + i := by
    apply Nat.dvd_of_mod_eq_zero
    have hr := Nat.mod_lt a hp.pos
    rw [Nat.add_mod]
    dsimp [i]
    rw [Nat.mod_mod, Nat.add_mod_mod, Nat.add_sub_of_le hr.le, Nat.mod_self]
  by_cases h2 : p ^ 2 ∣ a + i
  · have hl : p ^ 2 ≤ a + i := Nat.le_of_dvd (by omega) h2
    have hm' : 2 * p ≤ m := by
      by_cases h3 : 3 ≤ p
      · nlinarith
      · omega
    refine ⟨i + p, by omega, ?_, ?_⟩
    · rw [← add_assoc]
      exact dvd_add hd (dvd_refl _)
    · rw [← add_assoc, ← Nat.dvd_add_iff_right h2]
      exact prime_simple p hp
  · exact ⟨i, by omega, hd, h2⟩

theorem interval_iff {k m a d : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m)
    (ha : 0 < a) (ham : a ≤ m) (hd : 0 < d) :
    Progression k m (a * d) d ↔ Full k d ∧ primorial (a + m - 1) ^ k ∣ d := by
  constructor
  · intro h
    have hf : ∀ i < m, Full k (d * (a + i * 1)) := by
      intro i hi
      rw [show d * (a + i * 1) = a * d + i * d by ring]
      exact h i hi
    have hg := full_factor (by omega) hd (Nat.coprime_one_right a) hf
    refine ⟨hg, power_product (fun _ t => (mem_filter.mp t).2) ?_⟩
    intro p ht
    obtain ⟨ht, hp⟩ := mem_filter.mp ht
    obtain ⟨i, hi, hpd, hpn⟩ := simple_slot hm ham hp (Nat.le_of_lt_succ (mem_range.mp ht))
    have hc := full_cover hk hd hf i hi p hp
    rw [mul_one] at hc
    exact hg.2 p hp (dvd_trans ((hc hpd).resolve_left hpn) (Nat.prod_primeFactors_dvd d))
  · rintro ⟨hf, hm'⟩ i hi
    rw [← add_mul]
    refine ⟨Nat.mul_pos (by omega) hd, ?_⟩
    intro p hp hdiv
    rcases hp.dvd_mul.mp hdiv with h | h
    · have hle := Nat.le_of_dvd (by omega) h
      have hpd := prime_dvd_primorial hp (show p ≤ a + m - 1 by omega)
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow_of_dvd hpd k) hm') _
    · exact dvd_mul_of_dvd_right (hf.2 p hp h) _

theorem full_power {s k : ℕ} (hs : 0 < s) : Full k (s ^ k) :=
  ⟨Nat.pow_pos hs, fun _ hp hd => pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) k⟩

end Steps
