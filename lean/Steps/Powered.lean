import Steps.Support
import Steps.SecondMinimum

/-! Large distinct factors force a larger step up to an order-dependent height. -/

namespace Steps

open Nat Finset

lemma support_power {m a b k y : ℕ} (hk : 0 < k) (ha : 0 < a)
    (ht : top m a b ≤ y^k) :
    support m a b ≤ weight k m a b * primorial y := by
  apply Nat.le_of_dvd (Nat.mul_pos (weight_pos _ _ _ _) (primorial_pos _))
  apply prod_primes_dvd _ (fun _ h => (Nat.prime_of_mem_primeFactors h).prime)
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  obtain ⟨i, hi, hd⟩ := (h.prime.dvd_finset_prod_iff _).mp (Nat.dvd_of_mem_primeFactors hp)
  by_cases hq : p^k ∣ a+i*b
  · have hm := (Nat.le_of_dvd (show 0 < a+i*b by omega) hq).trans
      ((term_le (mem_range.mp hi)).trans ht)
    exact dvd_mul_of_dvd_right (prime_dvd_primorial h
      ((Nat.pow_le_pow_iff_left hk.ne').mp hm)) _
  exact dvd_mul_of_dvd_left (forced ha (mem_range.mp hi) h hd hq) _

theorem support_cost_cap {m a b v : ℕ} (hv : 0 < v) (hm : 2^(6*v+3) ≤ m)
    (ha : 0 < a) (hab : a.Coprime b) (hs : support m a b ≤ 4^(v*m)) :
    top m a b < m^2 := by
  have hm2 : 2 ≤ m := le_trans (by decide : 2 ≤ 2^1)
    ((Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ 6*v+3)).trans hm)
  by_contra! he
  have hc := many_primes hm2 ha hab he
  let F := allPrimes m a b
  let T := F ∩ range (m/8)
  have hf : T ⊆ F := inter_subset_left
  have hx : T.card ≤ m/8 :=
    (card_le_card (show T ⊆ range (m/8) from inter_subset_right)).trans_eq (card_range _)
  have hq := card_sdiff_add_card_eq_card hf
  have hb : 3*m ≤ 8*(F\T).card := by change m ≤ 2*F.card at hc; omega
  have hr : 2^(6*v) ≤ m/8 := by
    rw [pow_add] at hm
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hm
  have hl : (2^(6*v))^(F\T).card ≤ ∏ p ∈ F\T,p := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    exact hr.trans (le_of_not_gt fun hu => hp' (mem_inter.mpr ⟨hp,mem_range.mpr hu⟩))
  have ht : 0 < ∏ p ∈ T,p := prod_pos fun p hp => (prime_of_all (hf hp)).pos
  have hle : (2^(6*v))^(F\T).card ≤ 4^(v*m) := by
    have hg := hl.trans (Nat.le_mul_of_pos_right _ ht)
    rw [prod_sdiff hf] at hg
    exact hg.trans hs
  rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_mul] at hle
  have hi := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  nlinarith only [hi, Nat.mul_le_mul_left v hb, Nat.mul_pos hv (show 0 < m by omega)]

theorem powered_cap {m a b k v L : ℕ} (hk : 0 < k) (hv : 0 < v)
    (hm : 2^(6*(L+v)+3) ≤ m) (ha : 0 < a) (hab : a.Coprime b)
    (hs : weight k m a b ≤ (4^v)^m) (ht : top m a b ≤ (L*m)^k) :
    top m a b < m^2 := by
  apply support_cost_cap (by omega) hm ha hab
  rw [add_mul, pow_add, mul_comm (4^(L*m)), pow_mul 4 v m]
  exact (support_power hk ha ht).trans (Nat.mul_le_mul hs (primorial_le_4_pow _))

theorem weight_of_run {k m N d W c : ℕ} (hk : 0 < k) (hm : 2 ≤ m)
    (hn : 0 < N) (hf : Progression k m N d)
    (hc : 0 < c) (hb : c ≤ d / N.gcd d) (hw : d ≤ W^k*c) :
    weight k m (N / N.gcd d) (d / N.gcd d) ≤ W := by
  have hg : 0 < N.gcd d := Nat.gcd_pos_of_pos_left _ hn
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
  have he' := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
  have ha := Nat.pos_of_mul_pos_left (he.symm ▸ hn : 0 < N.gcd d * (N / N.gcd d))
  have hh := (shape_iff (k := k) hm ha (Nat.coprime_div_gcd_div_gcd hg) hg).mp
    (by rwa [he, he'])
  exact (Nat.pow_le_pow_iff_left hk.ne').mp (Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul (Nat.le_of_dvd hg hh.2) hb).trans (he'.trans_le hw)) hc)

lemma normalized_pos {N d : ℕ} (hn : 0 < N) (hd : 0 < d) :
    0 < N/N.gcd d ∧ 0 < d/N.gcd d ∧ (N/N.gcd d).Coprime (d/N.gcd d) :=
  ⟨Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn),
   Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ hn),
   Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hn)⟩

lemma first_cost {k m N d W : ℕ} (hk : 0 < k) (hm : 2 ≤ m)
    (hn : 0 < N) (hd : 0 < d) (hf : Progression k m N d) (hw : d ≤ W^k) :
    weight k m (N/N.gcd d) (d/N.gcd d) ≤ W :=
  weight_of_run (c := 1) hk hm hn hf (by decide) (normalized_pos hn hd).2.1
    (by rwa [mul_one])

lemma other_cost {k m N d W : ℕ} (hk : 0 < k) (hm : 2 ≤ m)
    (hn : 0 < N) (hd : 0 < d) (hf : Progression k m N d) (hw : d ≤ W^k*2)
    (hnd : ¬d ∣ N) : weight k m (N/N.gcd d) (d/N.gcd d) ≤ W := by
  apply weight_of_run hk hm hn hf (by decide : 0 < 2) _ hw
  by_contra! h
  have hp := (normalized_pos hn hd).2.1
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
  rw [show d/N.gcd d = 1 by omega, mul_one] at he
  exact hnd (he ▸ (show N.gcd d ∣ N from Nat.gcd_dvd_left _ _))

theorem height_power_runs {k m N d q L : ℕ} (hk : 2 ≤ k) (hL : 0 < L)
    (hm : 2^(6*(L+1)+3) ≤ m) (hn : 0 < N) (hd : 0 < d)
    (hw : d ≤ window m ^ k) (hq : Missing d q)
    (ht : top m (N/N.gcd d) (d/N.gcd d) ≤ (L*m)^k) :
    Progression k m N d ↔ Full k d ∧ ∃ u : ℕ, 0 < u ∧ N = u*d ∧ u+m ≤ q := by
  have hm' : 64 ≤ m := le_trans (by decide : 64 ≤ 2^15)
    ((Nat.pow_le_pow_right (by decide) (by omega : 15 ≤ 6*(L+1)+3)).trans hm)
  rw [← low_runs hk (by omega) le_rfl hn hd hw hq]
  refine ⟨fun h => ⟨h,?_⟩, fun h => h.1⟩
  obtain ⟨ha,_,hab⟩ := normalized_pos hn hd
  have hs := (first_cost (by omega) (by omega) hn hd h hw).trans (window_upper hm')
  exact (powered_cap (by omega : 0 < k) (by decide : 0 < 1) hm ha hab
    (by rwa [pow_one]) ht).le

theorem height_power_other {k m N d L : ℕ} (hk : 2 ≤ k) (hm : 2^33 ≤ m)
    (hc : 2^(6*(L+2)+3) ≤ m) (hp : PrimeTest m) (hn : 0 < N) (hd : 0 < d)
    (hw : d ≤ secondWindow m ^ k * 2)
    (ht : top m (N/N.gcd d) (d/N.gcd d) ≤ (L*m)^k) :
    Progression k m N d ∧ ¬d ∣ N ↔ OddForm k m N d := by
  rw [← second_low hk hm hp hn hd hw]
  refine ⟨fun h => ⟨h.1,h.2,?_⟩, fun h => ⟨h.1,h.2.1⟩⟩
  obtain ⟨ha,_,hab⟩ := normalized_pos hn hd
  have hs := (other_cost (by omega) (by omega) hn hd h.1 hw h.2).trans (second_upper hm hp)
  exact (powered_cap (by omega : 0 < k) (by decide : 0 < 2) hc ha hab hs ht).le

end Steps
