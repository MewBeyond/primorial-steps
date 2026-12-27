import Steps.WinningStarts

/-! A large prime separates any two entries, regardless of their rates. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

lemma top_prime {b : ℕ} (hb : 2 ≤ b) (law : Law b) :
    ∀ᶠ m : ℕ in atTop, ∀ r ∈ units b,
      ∃ p ∈ primes b r 1 (b*m), (b-1)*m < p := by
  have h : 0 < b := by omega
  filter_upwards [profile_estimate h law h (by norm_num : 0 < (1:ℝ)/3),
    eventually_ge_atTop 1] with m he hm r hr
  have hc := (mem_units.mp hr).2.2
  have hh := Nat.le_mul_of_pos_left m (by omega : 0 < b-1)
  have hl := Nat.mul_le_mul_right m (Nat.sub_le b 1)
  have ha := (abs_le.mp (he r hc 1 (one_unit h) ((b-1)*m) (by omega) hl)).2
  have hd := (abs_le.mp (he r hc 1 (one_unit h) (b*m) (by omega) le_rfl)).1
  by_contra! hn
  have hsub : primes b r 1 (b*m) ⊆ primes b r 1 ((b-1)*m) := by
    intro p hp
    exact mem_primes.mpr ⟨(mem_primes.mp hp).1,hn p hp,(mem_primes.mp hp).2.2⟩
  have hu := mul_le_mul_of_nonneg_left (mass_mono hsub) (phi_pos h).le
  have hs : (b-1)*m + m = b*m := by rw [← Nat.succ_mul,show (b-1).succ = b by omega]
  have hs' : (((b-1)*m:ℕ):ℝ) + m = ((b*m:ℕ):ℝ) := by exact_mod_cast hs
  linarith only [hu,ha,hd,hs',show (0:ℝ) < m by positivity]

lemma top_divides {p b m r k : ℕ} (hr : r ∈ units b) (hm : 0 < m) (hk : 0 < k)
    (hp : p ∈ primes b r 1 (b*m)) : p ∣ stepAt (b,r) m k := by
  have hp' : p ∈ primes b r 1 (top m r b / 1) := by rwa [class_edges hr (by decide) hm,Nat.div_one]
  have h : 0 < b := (mem_units.mp hr).1.trans_le (mem_units.mp hr).2.1
  have h₁ : p ∈ pool m r b := mem_biUnion.mpr ⟨1,one_unit h,hp'⟩
  exact dvd_mul_of_dvd_left (dvd_pow (dvd_prod_of_mem (fun i => i) h₁) hk.ne') _

lemma pool_of_dvd_step {d s m k p : ℕ} (hd : 0 < d) (hp : p.Prime) (hu : d < p)
    (h : p ∣ stepAt (d,s) m k) : p ∈ pool m s d := by
  rcases hp.dvd_mul.mp h with h|h
  · obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finset_prod_iff (fun i => i)).mp (hp.dvd_of_dvd_pow h)
    rwa [(Nat.prime_dvd_prime_iff_eq hp (mem_pool.mp hq).1).mp hdiv]
  exact False.elim (hu.not_ge (Nat.le_of_dvd hd h))

lemma top_separates {p b m r d s k : ℕ} (hr : r ∈ units b) (hs : s ∈ units d)
    (hb : 2 ≤ b) (hm : b ≤ m) (hdb : d ≤ b)
    (hp : p ∈ primes b r 1 (b*m)) (hu : (b-1)*m < p)
    (h : p ∣ stepAt (d,s) m k) : d = b ∧ s = r := by
  obtain ⟨h₁,_,h₂⟩ := mem_primes.mp hp
  have hs' := mem_units.mp hs
  have hh := Nat.le_mul_of_pos_left m (by omega : 0 < b-1)
  obtain ⟨_,j,hj,hl,he⟩ := mem_pool.mp
    (pool_of_dvd_step (by omega) h₁ (by omega) h)
  have ht : top m s d ≤ d*m := by
    unfold top
    rw [mul_comm d,← Nat.sub_add_cancel (by omega : 1 ≤ m)] -- expand the last block
    simp only [Nat.add_sub_cancel,Nat.add_mul,one_mul]
    omega
  have ha := (mem_units.mp hj).1
  have hd : d = b := by
    by_contra hn
    have := Nat.mul_le_mul_right m (show d ≤ b-1 by omega)
    have := Nat.le_mul_of_pos_left p ha
    omega
  subst d
  have hj' : j = 1 := by
    by_contra hn
    have := Nat.mul_le_mul_right p (show 2 ≤ j by omega)
    have hmb : (b-1)*m + m = b*m := by
      rw [← Nat.succ_mul,show (b-1).succ = b by omega]
    omega
  subst j
  exact ⟨rfl,eq_unit hs hr (he.symm.trans h₂)⟩

end Steps.Slope.Race
