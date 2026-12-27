import Steps.Residues
import Steps.Carrier

/-! Large-square slots and a common multiple for the other slots. -/

namespace Steps

open Nat Finset
open scoped Classical

noncomputable def largeRoots (m R a b : ℕ) : Finset ℕ :=
  (range m).filter fun i => ∃ t x : ℕ, 0 < t ∧ R < x ∧ a + i * b = t * x ^ 2

noncomputable def exceptional (m a b : ℕ) : Finset ℕ := largeRoots m m a b

/-- The cofactor and one divisor of b uniquely label a large-square slot. -/
theorem exceptional_bound {m a b : ℕ} (hm : 0 < m) (hb : 0 < b) (hab : a.Coprime b) :
    (exceptional m a b).card ≤ top m a b / m ^ 2 * b.divisors.card := by
  let E := exceptional m a b
  have aux (i : ℕ) : ∃ t x : ℕ, i ∈ E → 0 < t ∧ m < x ∧ a + i * b = t * x ^ 2 := by
    by_cases hi : i ∈ E
    · obtain ⟨t, x, h⟩ := (mem_filter.mp hi).2
      exact ⟨t, x, fun _ => h⟩
    · exact ⟨0, 0, fun h => (hi h).elim⟩
  choose t x hx using aux
  let f (i : ℕ) := (t i - 1, key a b (t i) (x i))
  let T := range (top m a b / m ^ 2) ×ˢ b.divisors
  have hmap : Set.MapsTo f (↑E) (↑T) := by
    intro i hi
    obtain ⟨ht, hp, he⟩ := hx i hi
    have hv : t i ≤ top m a b / m ^ 2 := by
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos hm)).mpr
      have hh := term_le (a := a) (b := b) (mem_range.mp (mem_filter.mp hi).1)
      rw [he] at hh
      exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.le _)) hh
    exact mem_product.mpr ⟨mem_range.mpr (show t i - 1 < _ by omega),
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hb.ne'⟩⟩
  have hinj : Set.InjOn f (↑E) := by
    intro i hi j hj he
    obtain ⟨hti, hpi, hei⟩ := hx i hi
    obtain ⟨htj, hpj, hej⟩ := hx j hj
    have ht : t i = t j := by
      have hv : t i - 1 = t j - 1 := congrArg Prod.fst he
      omega
    have hk : key a b (t i) (x i) = key a b (t j) (x j) := congrArg Prod.snd he
    rw [← ht] at hej hk
    exact key_unique hb hab hti hei hej (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) hpi hpj hk
  simpa only [T, card_product, card_range] using card_le_card_of_injOn f hmap hinj

lemma small_power_carrier {m B p r e : ℕ} (hp : p.Prime) (ht : p ≤ m)
    (hB : ∀ x : ℕ, 0 < x → x ≤ m → x ∣ B) (he : p ^ e ≤ m ^ r) :
    p ^ e ∣ B ^ (2 * r) := by
  let l := Nat.log p m
  have hm : 0 < m := hp.pos.trans_le ht
  have hl : 1 ≤ l := Nat.le_log_of_pow_le hp.one_lt (by rwa [pow_one])
  have hv := pow_dvd_pow_of_dvd (hB (p ^ l) (Nat.pow_pos hp.pos)
    (Nat.pow_log_le_self _ hm.ne')) (2 * r)
  rw [← pow_mul] at hv
  have hml : m ≤ p ^ (2 * l) := (Nat.lt_pow_succ_log_self hp.one_lt m).le.trans
    (Nat.pow_le_pow_right hp.pos (by dsimp [l] at *; omega))
  have hu := he.trans (Nat.pow_le_pow_left hml r)
  rw [← pow_mul, show 2 * l * r = l * (2 * r) by ring] at hu
  exact dvd_trans (pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp hu)) hv

/-- Outside the exceptional set every larger prime occurs simply. -/
lemma root_carrier {m a b B S R r : ℕ} (ha : 0 < a)
    (hB : ∀ x : ℕ, 0 < x → x ≤ R → x ∣ B)
    (hs : Covers m a b S) (hh : top m a b ≤ R ^ r) :
    ∀ i < m, a + i * b ∣ S * B ^ (2 * r) * ∏ j ∈ largeRoots m R a b, (a + j * b) := by
  intro i hi
  by_cases he : i ∈ largeRoots m R a b
  · exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ he) _
  apply dvd_mul_of_dvd_left
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  have hl : 0 < a + i * b := by omega
  have hu := (Nat.le_of_dvd hl hd).trans ((term_le hi).trans hh)
  rcases le_or_gt p R with hm | hm
  · exact dvd_mul_of_dvd_right (small_power_carrier hp hm hB hu) _
  have h2 : ¬ p ^ 2 ∣ a + i * b := by
    intro h
    obtain ⟨t, ht⟩ := h
    exact he (mem_filter.mpr ⟨mem_range.mpr hi, t, p,
      Nat.pos_of_mul_pos_left (ht ▸ hl), hm, ht.trans (mul_comm _ _)⟩)
  have hk : k < 2 := lt_of_not_ge (fun h => h2 (Nat.pow_dvd_of_le_of_pow_dvd h hd))
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · simp
  rw [pow_one] at hd ⊢
  exact dvd_mul_of_dvd_left ((hs i hi p hp hd).resolve_left h2) _
/-- All small primes are paid for by B^6, and every large prime outside E is simple. -/
lemma cubic_carrier {m a b B S : ℕ} (ha : 0 < a)
    (hB : ∀ x : ℕ, 0 < x → x ≤ m → x ∣ B)
    (hs : Covers m a b S) (hh : top m a b ≤ m ^ 3) :
    ∀ i < m, a + i * b ∣ S * B ^ 6 * ∏ j ∈ exceptional m a b, (a + j * b) :=
  root_carrier (r := 3) ha hB hs hh

end Steps
