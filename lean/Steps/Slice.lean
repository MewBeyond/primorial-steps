import Steps.ParityBound

/-! An integer abc estimate at one rational exponent. Retain the radical
    of the step, even if the step contains large powers. -/

namespace Steps.Pack

open Nat Finset
open scoped Classical

def Slice (e K : ℕ) : Prop :=
  ∀ a c : ℕ, 0 < a → 0 < c → a.Coprime c →
    (a+c)^(e-1) ≤ K * rad (a*c*(a+c))^e

def IntegerFamily : Prop := ∀ e : ℕ, 2 ≤ e → ∃ K : ℕ, 0 < K ∧ Slice e K

lemma support_dvd {a b F y D g r n : ℕ} (hf : 0 < F) (hy : 0 < y)
    (ha : g * a * (g * b) ∣ F ^ r) (hd : g * (b - a) = y ^ n * D) :
    rad (a * (b - a) * b) ∣ rad F * (rad y * D) := by
  apply prod_primes_dvd _ (fun _ h => (prime_of_mem_primeFactors h).prime)
  intro p ht
  have h := prime_of_mem_primeFactors ht
  have hu := dvd_of_mem_primeFactors ht
  have aux (hv : p ∣ g * a * (g * b)) : p ∣ rad F * (rad y * D) := by
    have hx := h.dvd_of_dvd_pow (dvd_trans hv ha)
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ (show p ∈ F.primeFactors from
      Nat.mem_primeFactors.mpr ⟨h, hx, hf.ne'⟩)) _
  rcases h.dvd_mul.mp hu with hu | hu
  · rcases h.dvd_mul.mp hu with hu | hu
    · exact aux (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu _) _)
    · have hh : p ∣ y ^ n * D := hd ▸ dvd_mul_of_dvd_right hu g
      apply dvd_mul_of_dvd_right
      rcases h.dvd_mul.mp hh with hh | hh
      · exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ (show p ∈ y.primeFactors from
          Nat.mem_primeFactors.mpr ⟨h,h.dvd_of_dvd_pow hh,hy.ne'⟩)) _
      · exact dvd_mul_of_dvd_right hh _
  · exact aux (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hu _) _)

/-- Integer abc with a known factor of the difference, retaining one factor K. -/
theorem exact_difference {A B F y K D r n e : ℕ} (habc : Slice e K)
    (hA : 0 < A) (hf : 0 < F) (hy : 0 < y) (hd : 0 < D)
    (hs : A * B ∣ F ^ r) (he : A + y ^ n * D = B) :
    B ^ (e-1) ≤ (A.gcd B) ^ (e-1) * (K * (rad F * (rad y * D)) ^ e) := by
  have hp := Nat.gcd_pos_of_pos_left B hA
  have h : A < B := by rw [← he]; exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pow_pos hy) hd)
  let g := A.gcd B
  let a := A / g
  let b := B / g
  have hga : g * a = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ha : 0 < a := Nat.pos_of_mul_pos_left (hga.symm ▸ hA : 0 < g * a)
  have hb : a < b := Nat.lt_of_mul_lt_mul_left (by rwa [hga, hgb])
  have hc : a.Coprime (b - a) := (Nat.coprime_sub_self_right hb.le).mpr
    (Nat.coprime_div_gcd_div_gcd hp)
  have hpow := habc _ _ ha (Nat.sub_pos_of_lt hb) hc
  rw [Nat.add_sub_of_le hb.le] at hpow
  have hdiff : g * (b - a) = y ^ n * D := by
    rw [Nat.mul_sub_left_distrib, hga, hgb]
    omega
  have hr := support_dvd (a := a) (b := b) (r := r) hf hy (by rwa [hga, hgb]) hdiff
  have hr' := Nat.le_of_dvd (Nat.mul_pos (rad_pos F) (Nat.mul_pos (rad_pos y) hd)) hr
  calc
    _ = g ^ (e-1) * b ^ (e-1) := by rw [← mul_pow, hgb]
    _ ≤ _ := Nat.mul_le_mul_left _ (hpow.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr' _)))

lemma bound_larger {A B F y K G L U V n d e : ℕ}
    (hk : 0 < K) (habc : Slice e K) (he' : 0 < e)
    (hA : 0 < A) (hB : 0 < B) (hf : 0 < F) (hy : 0 < y) (hl : 0 < L)
    (hg : A.gcd B ≤ G) (hs : A * B ∣ F ^ d)
    (he : A + y ^ n * V = B + y ^ n * U) (hv : V ≤ L) (hab : A ≤ B) :
    B ^ (e-1) ≤ (K * G * (rad F * (rad y * L))) ^ e := by
  have hp := Nat.gcd_pos_of_pos_left B hA
  rcases eq_or_lt_of_le hab with h | h
  · subst A
    rw [Nat.gcd_self] at hg
    have hb := hg.trans (Nat.le_mul_of_pos_left _ hk)
    have ht := hb.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (rad_pos F) (Nat.mul_pos (rad_pos y) hl)))
    exact (Nat.pow_le_pow_right hB (Nat.sub_le _ _)).trans (Nat.pow_le_pow_left ht _)
  have huv : U < V := Nat.lt_of_mul_lt_mul_left
    (show y ^ n * U < y ^ n * V by omega)
  have hdiff : A + y ^ n * (V - U) = B := by rw [Nat.mul_sub_left_distrib]; omega
  have ht := exact_difference habc hA hf hy (Nat.sub_pos_of_lt huv) hs hdiff
  have hr := Nat.mul_le_mul_left (rad F) (Nat.mul_le_mul_left (rad y) ((Nat.sub_le V U).trans hv))
  have hk' : K ≤ K ^ e := by
    simpa using Nat.pow_le_pow_right hk (by omega : 1 ≤ e)
  refine ht.trans ?_
  have hg' := (Nat.pow_le_pow_left hg (e-1)).trans
    (Nat.pow_le_pow_right (hp.trans_le hg) (Nat.sub_le _ _))
  exact (Nat.mul_le_mul hg' (Nat.mul_le_mul hk' (Nat.pow_le_pow_left hr _))).trans
    (by rw [← mul_assoc, mul_comm (G ^ e), ← mul_pow, ← mul_pow])

end Steps.Pack
