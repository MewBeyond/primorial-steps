import Steps.Primorial

/-! Integer common multiples and the prime powers that a cover must pay for. -/

namespace Steps

open Nat Finset

private lemma cross_carry {p k a b : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hb : b ≤ a) (hu : a < p ^ k) (ht : p ^ k ≤ a + b) :
    p ∣ (a + b).choose b := by
  rw [← pow_one p, hp.pow_dvd_iff_le_factorization (Nat.choose_pos (Nat.le_add_left _ _)).ne',
    Nat.factorization_choose' hp (show Nat.log p (a + b) < Nat.log p (a + b) + k + 1 by omega)]
  apply Nat.succ_le_iff.mpr
  apply Finset.card_pos.mpr
  refine ⟨k, mem_filter.mpr ⟨mem_Ico.mpr ⟨hk, by omega⟩, ?_⟩⟩
  rw [Nat.mod_eq_of_lt (hb.trans_lt hu), Nat.mod_eq_of_lt hu, add_comm]
  exact ht

/-- A positive multiple of each of 1,...,r, bounded by 4^r. -/
theorem small_carrier (r : ℕ) :
    ∃ B : ℕ, 0 < B ∧ B ≤ 4 ^ r ∧ ∀ u : ℕ, 0 < u → u ≤ r → u ∣ B := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : r ≤ 1
    · refine ⟨1, by decide, Nat.one_le_pow _ _ (by decide), ?_⟩
      intro u hu hr
      rw [show u = 1 by omega]
    let a := (r + 1) / 2
    let b := r / 2
    have ha : a < r := by dsimp [a]; omega
    have hb : b ≤ a := by dsimp [a, b]; omega
    have he : a + b = r := by dsimp [a, b]; omega
    obtain ⟨B, hB, hu, hs⟩ := ih a ha
    have hc : 0 < (a + b).choose b := Nat.choose_pos (Nat.le_add_left _ _)
    refine ⟨B * (a + b).choose b, Nat.mul_pos hB hc, ?_, ?_⟩
    · have hl : (a + b).choose b ≤ 4 ^ b := by
        have H : (a + b).choose b ≤ 2 ^ (a + b - 1) := by
          conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ a + b by omega)]
          exact Nat.choose_succ_le_two_pow _ _
        rw [show 4 = 2 ^ 2 by decide, ← pow_mul]
        exact H.trans (Nat.pow_le_pow_right (by decide) (by dsimp [a, b]; omega))
      exact (Nat.mul_le_mul hu hl).trans_eq (by rw [← pow_add, he])
    intro u hpos hr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hd
    have ht := (Nat.le_of_dvd hpos hd).trans hr
    rcases le_or_gt (p ^ k) a with hle | hgt
    · exact dvd_mul_of_dvd_left (hs _ (Nat.pow_pos hp.pos) hle) _
    cases k with
    | zero => simp
    | succ k =>
      have hv : p ^ k ≤ a := by
        rw [pow_succ] at ht
        have := Nat.mul_le_mul_left (p ^ k) hp.two_le
        omega
      rw [pow_succ]
      exact Nat.mul_dvd_mul (hs _ (Nat.pow_pos hp.pos) hv)
        (cross_carry hp (by omega) hb hgt (by rwa [he]))

/-- A repeated prime at a covered term is forced into S if a neighbour exists. -/
lemma hit_small {m a b i p S : ℕ} (hab : a.Coprime b) (hs : Covers m a b S)
    (hi : i < m) (hp : p.Prime) (hd : p ∣ a + i * b) (hm : 2 * p ≤ m) : p ∣ S := by
  rcases hs i hi p hp hd with h | h
  · have hn : ¬ p ∣ b := by
      have hg := Nat.Coprime.coprime_dvd_left hd ((Nat.coprime_add_mul_right_left _ _ _).mpr hab)
      exact hp.coprime_iff_not_dvd.mp hg
    have hh : ¬ p ^ 2 ∣ p * b := by
      rw [sq]
      exact fun hu => hn (Nat.dvd_of_mul_dvd_mul_left hp.pos hu)
    by_cases ht : i + p < m
    · have he : a + (i + p) * b = a + i * b + p * b := by ring
      have hh' := hs (i + p) ht p hp (by rw [he]; exact dvd_add hd (dvd_mul_right _ _))
      rw [he, ← Nat.dvd_add_iff_right h] at hh'
      exact hh'.resolve_left hh
    · have he : a + i * b = a + (i - p) * b + p * b := by
        rw [add_assoc, ← add_mul, Nat.sub_add_cancel (by omega)]
      rw [he] at h hd
      have h' := (Nat.dvd_add_iff_left (dvd_mul_right p b)).mpr hd
      refine (hs (i - p) (by omega) p hp h').resolve_left ?_
      exact fun hu => hh ((Nat.dvd_add_iff_right hu).mpr h)
  · exact h

lemma term_le {m a b i : ℕ} (h : i < m) : a + i * b ≤ top m a b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (show i ≤ m - 1 by omega)) _

/-- For an odd prime-power exponent at least three, p must be small. -/
lemma square_carrier {m a b S B : ℕ} (hm : 8 ≤ m) (ha : 0 < a) (hab : a.Coprime b)
    (hs : Covers m a b S) (ht : top m a b ≤ m ^ 2)
    (hB : ∀ u : ℕ, 0 < u → u ≤ Nat.sqrt (top m a b) → u ∣ B) :
    ∀ i < m, a + i * b ∣ S * B ^ 2 := by
  intro i hi
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  have hl := (Nat.le_of_dvd (show 0 < a + i * b by omega) hd).trans (term_le hi)
  have hu : p ^ (k / 2) ≤ Nat.sqrt (top m a b) := by
    apply Nat.le_sqrt.mpr
    rw [← sq, ← pow_mul]
    exact (Nat.pow_le_pow_right hp.pos (show k / 2 * 2 ≤ k by omega)).trans hl
  have hb := pow_dvd_pow_of_dvd (hB _ (Nat.pow_pos hp.pos) hu) 2
  rw [← pow_mul] at hb
  by_cases he : k = k / 2 * 2
  · exact dvd_mul_of_dvd_right (he.symm ▸ hb) _
  have hp' : p ∣ a + i * b := dvd_trans (dvd_pow_self _ (by omega : k ≠ 0)) hd
  by_cases hk : k = 1
  · subst k
    rw [pow_one]
    rcases hs i hi p hp hp' with h | h
    · have hu' := hB p hp.pos (Nat.le_sqrt.mpr (by
        rw [← sq]; exact (Nat.le_of_dvd (by omega) h).trans (term_le hi)))
      exact dvd_mul_of_dvd_right (dvd_trans hu' (dvd_pow_self _ (by decide : 2 ≠ 0))) _
    · exact dvd_mul_of_dvd_left h _
  have hps : p ∣ S := by
    have h3 : p ^ 3 ≤ m ^ 2 :=
      (Nat.pow_le_pow_right hp.pos (show 3 ≤ k by omega)).trans (hl.trans ht)
    have hpm : 2 * p ≤ m := by
      by_contra! hh
      have hp4 : 4 ≤ p := by omega
      nlinarith [Nat.mul_le_mul_left (p ^ 2) hp4]
    exact hit_small hab hs hi hp hp' hpm
  rw [show k = 1 + k / 2 * 2 by omega, pow_add, pow_one]
  exact Nat.mul_dvd_mul hps hb

end Steps
