import Steps.Primorial

/-! Exact local prime product tests. Only two residue classes are involved. -/

namespace Steps

open Nat Finset

set_option exponentiation.threshold 4096

def classPrimes (r x : ℕ) := (range (x + 1)).filter (fun p => p.Prime ∧ p % 3 = r)
def classProduct (r x : ℕ) := ∏ p ∈ classPrimes r x, p

def PrimeTest (m : ℕ) : Prop :=
  ∀ r : ℕ, r = 1 ∨ r = 2 →
    classProduct r (2 * m) ^ 500 ≤ 2 ^ (361 * (2 * m)) ∧
    2 ^ (360 * (3 * m - 2)) ≤ classProduct r (3 * m - 2) ^ 500 ∧
    2 ^ (360 * ((3 * m - 2) / 2)) ≤ classProduct r ((3 * m - 2) / 2) ^ 500

lemma classProduct_pos (r x : ℕ) : 0 < classProduct r x :=
  prod_pos fun _ hp => (mem_filter.mp hp).2.1.pos

private lemma prime_class {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have h : ¬3 ∣ p := fun ht => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp ht).symm
  omega

lemma triple_upper (x : ℕ) :
    primorial x ≤ 3 * (classProduct 1 x * classProduct 2 x) := by
  apply Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.mul_pos (classProduct_pos _ _) (classProduct_pos _ _)))
  apply prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.prime)
  intro p hp
  obtain ⟨hl, hp⟩ := mem_filter.mp hp
  by_cases h : p = 3
  · rw [h]; exact dvd_mul_right _ _
  apply dvd_mul_of_dvd_right
  rcases prime_class hp h with h | h
  · exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ (show p ∈ classPrimes 1 x from
      mem_filter.mpr ⟨hl, hp, h⟩)) _
  · exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (show p ∈ classPrimes 2 x from
      mem_filter.mpr ⟨hl, hp, h⟩)) _

theorem double_bound {m : ℕ} (hm : 2 ^ 33 ≤ m) (ht : PrimeTest m) :
    primorial (2 * m) ^ 1000 ≤ 2 ^ (2890 * m) := by
  have hu := Nat.mul_le_mul (ht 1 (Or.inl rfl)).1 (ht 2 (Or.inr rfl)).1
  rw [← mul_pow, ← pow_add] at hu
  have hh := Nat.pow_le_pow_left (triple_upper (2 * m)) 500
  rw [mul_pow] at hh
  have hl := hh.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) 500) hu)
  rw [← pow_mul, ← pow_add] at hl
  have := Nat.pow_le_pow_left hl 2
  rw [← pow_mul, ← pow_mul] at this
  exact this.trans (Nat.pow_le_pow_right (by decide) (by omega))

private lemma third_slot {a p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    ∃ i < p, p ∣ a + i * 3 := by
  let u := (p - a % p) % p
  have hu : u < p := Nat.mod_lt _ hp.pos
  have hd : p ∣ a + u := by
    apply Nat.dvd_of_mod_eq_zero
    have hr := Nat.mod_lt a hp.pos
    rw [Nat.add_mod]
    dsimp [u]
    rw [Nat.mod_mod, Nat.add_mod_mod, Nat.add_sub_of_le hr.le, Nat.mod_self]
  have h := prime_class hp hne
  rcases (by omega : u % 3 = 0 ∨ (u + p) % 3 = 0 ∨ (u + 2 * p) % 3 = 0) with hr | hr | hr
  · exact ⟨u / 3, by omega, by rwa [show u / 3 * 3 = u by omega]⟩
  · refine ⟨(u + p) / 3, by omega, ?_⟩
    rw [show (u + p) / 3 * 3 = u + p by omega, ← add_assoc]
    exact dvd_add hd (dvd_refl _)
  · refine ⟨(u + 2 * p) / 3, by omega, ?_⟩
    rw [show (u + 2 * p) / 3 * 3 = u + 2 * p by omega, ← add_assoc]
    exact dvd_add hd (dvd_mul_left _ _)

lemma third_cover {a M m : ℕ} (ha : 0 < a) (ha' : a ≤ m)
    (hd : ∀ i < m, a + i * 3 ∣ M) {r s : ℕ}
    (hr : r = a % 3) (h : (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1)) :
    classProduct r (3 * m - 2) * classProduct s ((3 * m - 2) / 2) ∣ M := by
  let A := classPrimes r (3 * m - 2)
  let B := classPrimes s ((3 * m - 2) / 2)
  have hn : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have := (mem_filter.mp hp).2.2
    have := (mem_filter.mp hq).2.2
    omega
  have he : classProduct r (3 * m - 2) * classProduct s ((3 * m - 2) / 2) =
      ∏ p ∈ A ∪ B, p := (Finset.prod_union hn).symm
  rw [he]
  apply prod_primes_dvd _ (fun p hp => (mem_union.mp hp).elim
    (fun h => (mem_filter.mp h).2.1.prime) (fun h => (mem_filter.mp h).2.1.prime))
  intro p hp
  have hs (hp : p.Prime) (hn : p ≠ 3) (hl : p ≤ m) : p ∣ M := by
    obtain ⟨i, hi, hdiv⟩ := third_slot (a := a) hp hn
    exact dvd_trans hdiv (hd i (hi.trans_le hl))
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨hl, hp, he⟩ := mem_filter.mp hp
    have := mem_range.mp hl
    rcases le_or_gt p m with hp' | hp'
    · exact hs hp (by omega) hp'
    have hu := hd ((p - a) / 3) (by omega)
    rwa [show a + (p - a) / 3 * 3 = p by omega] at hu
  · obtain ⟨hl, hp, he⟩ := mem_filter.mp hp
    have := mem_range.mp hl
    rcases le_or_gt p m with hp' | hp'
    · exact hs hp (by omega) hp'
    have hu := hd ((2 * p - a) / 3) (by omega)
    rw [show a + (2 * p - a) / 3 * 3 = 2 * p by omega] at hu
    exact dvd_trans (dvd_mul_left _ _) hu

end Steps
