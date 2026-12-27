import Steps.LogCubic

/-! For large orders the height range can grow with the order. -/

namespace Steps

open Nat

lemma high_carrier {r m a b B S : ℕ} (hr : 2 ≤ r) (ha : 0 < a)
    (hB : ∀ x : ℕ, 0 < x → x ≤ m → x ∣ B)
    (hc : ∀ i < m, ∀ p : ℕ, p.Prime → p ∣ a + i * b → p ^ r ∣ a + i * b ∨ p ∣ S)
    (ht : top m a b ≤ m ^ r) : ∀ i < m, a + i * b ∣ S ^ r * B ^ (2 * r) := by
  intro i hi
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  have hpos : 0 < a + i * b := by omega
  have hu := (Nat.le_of_dvd hpos hd).trans ((term_le hi).trans ht)
  rcases le_or_gt p m with hm | hm
  · exact dvd_mul_of_dvd_right (small_power_carrier hp hm hB hu) _
  have hh := Nat.pow_lt_pow_left hm (by omega : r ≠ 0)
  have he : e < r := by
    by_contra! h
    exact hh.not_ge ((Nat.pow_le_pow_right hp.pos h).trans hu)
  by_cases he0 : e = 0
  · simp [he0]
  have h1 := dvd_trans (dvd_pow_self _ he0) hd
  have h2 := (hc i hi p hp h1).resolve_left
    (fun h => hh.not_ge ((Nat.le_of_dvd hpos h).trans ((term_le hi).trans ht)))
  exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow p he.le) (pow_dvd_pow_of_dvd h2 r)) _

lemma order_height {k r m N d : ℕ} (hr : 2 ≤ r) (hk : r ≤ k) (hm : 4 ^ (4 * r) ≤ m)
    (hn : 0 < N) (hd : 0 < d) (hw : d ≤ window m ^ k)
    (ht : top m (N / N.gcd d) (d / N.gcd d) ≤ m ^ r)
    (h : Progression k m N d) : ReducedCap m N d := by
  let g := N.gcd d
  let a := N / g
  let b := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have he : g * a = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
  have he' : g * b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
  have ha : 0 < a := Nat.pos_of_mul_pos_left (he.symm ▸ hn : 0 < g * a)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hml : 64 ≤ m := le_trans (by decide : 64 ≤ 4 ^ 8)
    ((Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ 4 * r)).trans hm)
  have hf : ∀ i < m, Full k (g * (a + i * b)) := by
    intro i hi
    rw [mul_add, he, mul_left_comm, he']
    exact h i hi
  have hc : ∀ i < m, ∀ p : ℕ, p.Prime → p ∣ a + i * b → p ^ r ∣ a + i * b ∨ p ∣ rad g := by
    intro i hi p hp hpd
    by_cases hpg : p ∣ g
    · exact Or.inr (Finset.dvd_prod_of_mem (fun p => p)
        (show p ∈ g.primeFactors from mem_primeFactors.mpr ⟨hp, hpg, hg.ne'⟩))
    have hpk := ((hp.coprime_iff_not_dvd.mpr hpg).pow_left k).dvd_of_dvd_mul_left
      ((hf i hi).2 p hp (dvd_mul_of_dvd_right hpd _))
    exact Or.inl (Nat.pow_dvd_of_le_of_pow_dvd hk hpk)
  have hfg := full_factor (by omega) hg hab hf
  have hs : rad g ≤ 4 ^ m := by
    apply le_trans _ (window_upper hml)
    apply (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
    exact (Nat.le_of_dvd hg (full_rad hfg)).trans
      ((Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)).trans hw)
  obtain ⟨B, hB, hu, hv⟩ := small_carrier m
  have hpos := Nat.mul_pos (Nat.pow_pos (rad_pos g) : 0 < rad g ^ r)
    (Nat.pow_pos hB : 0 < B ^ (2 * r))
  change top m a b ≤ m ^ 2
  by_contra! hbad
  have hl : m * (m - 1) ≤ top m a b :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (by rw [← sq]; exact hbad.le)
  have hch := chord_lower (by omega) ha hab hpos (high_carrier hr ha hv hc ht) hl
  apply hch.not_gt
  calc
    _ ≤ (4 ^ m) ^ r * (4 ^ m) ^ (2 * r) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hs _) (Nat.pow_le_pow_left hu _)
    _ < (4 ^ (4 * r)) ^ (m - 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      have hm' : 3 * m < 4 * (m - 1) := by omega
      nlinarith [Nat.mul_lt_mul_of_pos_right hm' (by omega : 0 < r)]
    _ ≤ m ^ (m - 1) := Nat.pow_le_pow_left hm _

theorem order_band {k r m N d : ℕ} (hr : 2 ≤ r) (hk : r ≤ k) (hm : 4 ^ (4 * r) ≤ m)
    (hn : 0 < N) (hd : 0 < d) (hw : d ≤ window m ^ k)
    (ht : top m (N / N.gcd d) (d / N.gcd d) ≤ m ^ r) :
    Progression k m N d ↔ Normal k m N d := by
  have hl : 4 ≤ m := le_trans (by decide : 4 ≤ 4 ^ 8)
    ((Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ 4 * r)).trans hm)
  have h := low_band (hr.trans hk) hl hn hd hw
  exact ⟨fun hf => h.mp ⟨hf, order_height hr hk hm hn hd hw ht hf⟩, fun hu => (h.mpr hu).1⟩

end Steps
