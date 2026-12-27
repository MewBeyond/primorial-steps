import Steps.Classes

/-! At small starts, all primes in the class products have simple occurrences. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

lemma term_in_pool {m a b p i : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hi : i < m) (hp : p.Prime) (hd : p ∣ a+i*b) : p ∈ pool m a b := by
  obtain ⟨t,he⟩ := hd
  rw [mul_comm p] at he
  have ht : 0 < t := Nat.pos_of_mul_pos_right (show 0 < t*p from he ▸ (by omega : 0 < a+i*b))
  obtain ⟨r,hr,hu,hv,hq⟩ := positive_rep hb ht
  have he' : r*p ≡ a [MOD b] := (hq.mul_right p).trans
    (by rw [← he]; exact Nat.add_mul_mod_self_right a i b)
  exact mem_pool.mpr ⟨hp,r,mem_units.mpr ⟨hr,hu,(pair_coprime hc he').1⟩,
    (Nat.mul_le_mul_right p hv).trans (he ▸ term_le (a := a) (b := b) hi),he'⟩

lemma pool_covered {m a b p S : ℕ} (hm : 4*(b+1) ≤ m) (ha : 0 < a)
    (hb : 0 < b) (hc : a.Coprime b) (hu : a ≤ m) (hs : Covers m a b S)
    (hp : p ∈ pool m a b) : p ∣ S := by
  obtain ⟨hp,j,hj,ht,he⟩ := mem_pool.mp hp
  have hl : p ≤ m ∨ a ≤ j*p := by
    have := Nat.le_mul_of_pos_left p (mem_units.mp hj).1
    omega
  obtain ⟨i,hi,hd⟩ := hit (by omega) hb hc he ht hp hl
  rcases hs i hi p hp hd with h2 | h
  · have hx := (Nat.le_of_dvd (by omega : 0 < a+i*b) h2).trans (term_le hi)
    have ht : top m a b ≤ (b+1)*m := by
      unfold top
      nlinarith [Nat.mul_le_mul_right b (Nat.sub_le m 1)]
    have hle : 2*p ≤ m := by
      have hh : (2*p)^2 ≤ m^2 := by
        nlinarith [Nat.mul_le_mul_right m hm]
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hh
    exact hit_small hc hs hi hp hd hle
  exact h

theorem early_cost {m k a b : ℕ} (hm : 4*(b+1) ≤ m) (hk : 2 ≤ k)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hu : a ≤ m) :
    weight k m a b = cost m a b := by
  apply Nat.dvd_antisymm
  · apply prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.1.prime)
    intro p hp
    obtain ⟨hp,i,hi,hd,_⟩ := (mem_filter.mp hp).2
    exact dvd_prod_of_mem (fun p => p) (term_in_pool ha hb hc hi hp hd)
  apply prod_primes_dvd _ (fun _ hp => (mem_pool.mp hp).1.prime)
  exact fun _ hp => pool_covered hm ha hb hc hu (weight_cover hk ha m b) hp

lemma start_mono {m b r a : ℕ} (h : r ≤ a) (he : r ≡ a [MOD b]) :
    cost m r b ∣ cost m a b := by
  apply prod_primes_dvd _ (fun _ hp => (mem_pool.mp hp).1.prime)
  intro p hp
  obtain ⟨hp,j,hj,hl,hq⟩ := mem_pool.mp hp
  exact dvd_prod_of_mem (fun p => p) (mem_pool.mpr ⟨hp,j,hj,hl.trans
    (Nat.add_le_add_right h _),hq.trans he⟩)

theorem reduce_start {m a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ∃ r ∈ units b, r ≤ a ∧ r ≡ a [MOD b] ∧ cost m r b ∣ cost m a b := by
  obtain ⟨r,hr,hu,hl,he⟩ := positive_rep hb ha
  exact ⟨r, mem_units.mpr ⟨hr,hu,he.gcd_eq.trans hc.gcd_eq_one⟩,hl,he,start_mono hl he⟩

end Steps.Slope
