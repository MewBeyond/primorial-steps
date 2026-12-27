import Steps.PrimeCount
import Steps.UnitNumber

/-! Products of prime classes for an arbitrary reduced step. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

def part (b a j : ℕ) (s : Finset ℕ) := s.filter (fun p => j*p ≡ a [MOD b])

def primes (b a j x : ℕ) := part b a j (through x)

def pool (m a b : ℕ) := (units b).biUnion (fun j => primes b a j (top m a b / j))

def cost (m a b : ℕ) := ∏ p ∈ pool m a b, p

lemma mem_primes {b a j x p : ℕ} :
    p ∈ primes b a j x ↔ p.Prime ∧ p ≤ x ∧ j*p ≡ a [MOD b] := by
  simp only [primes, part, through, mem_filter, mem_range, Nat.lt_succ_iff]
  tauto

lemma mem_pool {m a b p : ℕ} :
    p ∈ pool m a b ↔ p.Prime ∧ ∃ j ∈ units b, j*p ≤ top m a b ∧ j*p ≡ a [MOD b] := by
  rw [pool, mem_biUnion]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨hp,hu,he⟩ := mem_primes.mp h
    exact ⟨hp,j,hj,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (mem_units.mp hj).1).mp hu,he⟩
  rintro ⟨hp,j,hj,hu,he⟩
  exact ⟨j,hj,mem_primes.mpr ⟨hp, (Nat.le_div_iff_mul_le (mem_units.mp hj).1).mpr
    (by rwa [mul_comm]),he⟩⟩

lemma cost_pos (m a b : ℕ) : 0 < cost m a b :=
  prod_pos fun _ hp => (mem_pool.mp hp).1.pos

lemma pair_coprime {b a j p : ℕ} (ha : a.Coprime b) (h : j*p ≡ a [MOD b]) :
    j.Coprime b ∧ p.Coprime b :=
  Nat.coprime_mul_iff_left.mp (h.gcd_eq.trans ha.gcd_eq_one)

lemma disjoint_classes {a b : ℕ} (ha : a.Coprime b)
    (s : ℕ → Finset ℕ) : (↑(units b) : Set ℕ).PairwiseDisjoint (fun j => part b a j (s j)) := by
  intro i hi j hj h
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have h₁ := (mem_filter.mp hp).2
  have h₂ := (mem_filter.mp hq).2
  have hc := (pair_coprime ha h₁).2.symm.gcd_eq_one
  exact h (eq_unit hi hj (Nat.ModEq.cancel_right_of_coprime hc (h₁.trans h₂.symm)))

lemma hit {m a j b p : ℕ} (hm : 0 < m) (hb : 0 < b) (ha : a.Coprime b)
    (he : j*p ≡ a [MOD b]) (hu : j*p ≤ top m a b)
    (hp : p.Prime) (hl : p ≤ m ∨ a ≤ j*p) : ∃ i < m, p ∣ a+i*b := by
  rcases hl with h | h
  · obtain ⟨i,hi,hd⟩ := slot hp.pos (pair_coprime ha he).2 a
    exact ⟨i,hi.trans_le h,hd⟩
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' h).mp he.symm
  have hx : a+i*b = j*p := by rw [mul_comm i, ← hi]; omega
  have hu' : i*b ≤ (m-1)*b := by unfold top at hu; omega
  have := Nat.le_of_mul_le_mul_right hu' hb
  exact ⟨i,by omega, by rw [hx]; exact dvd_mul_left _ _⟩

end Steps.Slope
