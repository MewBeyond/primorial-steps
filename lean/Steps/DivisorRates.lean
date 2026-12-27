import Steps.Exclusion

/-! One and two prime divisors force explicit gains over the harmonic sum. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


lemma add_factor {s p n : ℕ} (hn : 0 < n) (hs : s ∣ n)
    (hp : p.Prime) (hd : p ∣ n) (hc : p.Coprime s) :
    mean s n + avg p ≤ mean (s*p) n := by
  obtain ⟨w,rfl⟩ := hd
  exact (increment hp hc (Nat.pos_of_mul_pos_left hn)
    (hc.symm.dvd_of_dvd_mul_left hs)).2

lemma mean_bound {s n : ℕ} (hn : 0 < n) (hs : s ∣ n) :
    mean s n ≤ rate n := by
  suffices aux : ∀ k t : ℕ, n ≤ k+t → t ∣ n → mean t n ≤ rate n from
    aux n s (Nat.le_add_right _ _) hs
  intro k
  induction k with
  | zero =>
    intro t hk hd
    rw [show t = n by have := Nat.le_of_dvd hn hd; omega,mean_self]
  | succ k ih =>
    intro t hk hd
    by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬p ∣ t
    · obtain ⟨p,hp,hpn,hpt⟩ := h
      have hc := hp.coprime_iff_not_dvd.mpr hpt
      have ht := Nat.pos_of_dvd_of_pos hd hn
      have hu := Nat.mul_le_mul_left t hp.two_le
      have hl : 0 ≤ avg p := le_trans (by positivity) (avg_bounds hp.two_le).1
      exact le_trans (le_add_of_nonneg_right hl) ((add_factor hn hd hp hpn hc).trans
        (ih (t*p) (by omega) (hc.symm.mul_dvd_of_dvd_of_dvd hd hpn)))
    have he : sift t n = sift n n := by
      ext j
      rw [in_sift,in_sift]
      refine and_congr_right (fun _ => and_congr_right fun _ => ⟨fun hc => ?_,
        Nat.Coprime.coprime_dvd_right hd⟩)
      apply Nat.coprime_of_dvd
      intro p hp hj hpn
      exact h ⟨p,hp,hpn,hp.coprime_iff_not_dvd.mp
        (Nat.Coprime.coprime_dvd_left hj hc)⟩
    rw [← mean_self n]
    unfold mean weightSum size
    rw [he]

lemma factor_bound {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    harm n + avg p ≤ rate n := by
  have h := add_factor hn (one_dvd _) hp hd (coprime_one_right _)
  rw [mean_one hn,one_mul] at h
  exact h.trans (mean_bound hn hd)

lemma two_factors {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n)
    (hq : q.Prime) (he : q ∣ n) (hne : p ≠ q) :
    harm n + avg p + avg q ≤ rate n := by
  have h := add_factor hn (one_dvd _) hp hd (coprime_one_right _)
  rw [mean_one hn,one_mul] at h
  have hc := (coprime_primes hp hq).mpr hne
  exact (add_le_add_right h _).trans ((add_factor hn hd hq he hc.symm).trans
    (mean_bound hn (hc.mul_dvd_of_dvd_of_dvd hd he)))

lemma single_formula {p w : ℕ} (hp : p.Prime) (hw : 0 < w) :
    mean p (p*w) = harm (p*w) + (harm (p*w) - harm w) / ((p : ℝ)-1) := by
  have h := (increment hp (coprime_one_right p) hw (one_dvd w)).1
  rw [one_mul,mean_one (Nat.mul_pos hp.pos hw),mean_one hw] at h
  exact h

lemma prime_formula {p : ℕ} (hp : p.Prime) : rate p = harm p + avg p := by
  have h := single_formula hp (show 0 < 1 by decide)
  rw [mul_one,mean_self,harm_one] at h
  exact h

lemma square_formula {p : ℕ} (hp : p.Prime) :
    rate (p^2) = harm (p^2) + (harm (p^2) - harm p)/((p:ℝ)-1) := by
  have he : sift (p*p) (p*p) = sift p (p*p) := by
    ext j
    rw [in_sift,in_sift,coprime_mul_iff_right,and_self]
  have h : mean (p*p) (p*p) = mean p (p*p) := by
    unfold mean weightSum size
    rw [he]
  rw [sq,← mean_self,h,single_formula hp hp.pos]

end Steps.Slope
