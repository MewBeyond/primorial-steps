import Steps.PartsEndpoint

/-! A height comparison in three variables, retaining the first term.
    It controls small differences, small starts and small common divisors. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma interval_index {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    powerIndex m k + 1 + (m-1) = k*(m-1) := by
  rw [powerIndex]
  have h₁ : m-2+2 = m := by omega
  have h₂ : k-1+1 = k := by omega
  have h₃ : k-2+2 = k := by omega
  have h₄ : m-1+1 = m := by omega
  nlinarith only [congrArg (fun x => k*x) h₁,congrArg (fun x => k*x) h₄,
    congrArg (fun x => x*(m-2)) h₂,h₁,h₃,h₄]

lemma endpoint_charge {k m a b : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (ha : 0 < a) :
    rad (form m a b) ^ k ≤ a * top m a b ^ (m-1) * weight k m a b ^ (k-1) := by
  have hp : 0 < form m a b := prod_pos fun _ _ => by omega
  have hd : rad (form m a b) ^ k ∣ form m a b * weight k m a b ^ (k-1) := by
    apply power_product (fun _ h => Nat.prime_of_mem_primeFactors h)
    intro p h
    have hr := Nat.prime_of_mem_primeFactors h
    have hu := Nat.dvd_of_mem_primeFactors h
    by_cases ht : p ^ k ∣ form m a b
    · exact dvd_mul_of_dvd_left ht _
    obtain ⟨i,hi,hq⟩ := (hr.prime.dvd_finset_prod_iff (fun i => a+i*b)).mp hu
    have hn : ¬p ^ k ∣ a+i*b := fun hv => ht (hv.trans (dvd_prod_of_mem _ hi))
    have hw := forced ha (mem_range.mp hi) hr hq hn
    rw [show p^k = p * p^(k-1) by rw [← pow_succ',show (k-1).succ = k by omega]]
    exact Nat.mul_dvd_mul hu (pow_dvd_pow_of_dvd hw _)
  have he : form m a b ≤ a * top m a b ^ (m-1) := by
    have h₁ : m-1+1=m := by omega
    have he : form m a b = a * ∏ i ∈ range (m-1), (a+(i+1)*b) := by
      rw [form,← h₁,prod_range_succ',zero_mul,add_zero,mul_comm,h₁]
    rw [he]
    apply Nat.mul_le_mul_left
    rw [show top m a b^(m-1) = ∏ _ ∈ range (m-1), top m a b by rw [prod_const,card_range]]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => term_le
      (by have := mem_range.mp hi;omega : i+1<m))
  exact (Nat.le_of_dvd (Nat.mul_pos hp (Nat.pow_pos (weight_pos _ _ _ _))) hd).trans
    (Nat.mul_le_mul_right _ he)

lemma first_term_raise {m k a b t C : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (h : Pack.RadicalMarks m t C) :
    (top m a b ^ (powerIndex m k+1))^t ≤ (C * top m a b)^k *
      ((rad b)^k * a * weight k m a b ^ (k-1))^t := by
  let H := top m a b
  let W := weight k m a b
  have hp : 0 < H := by unfold H top;omega
  have hu := Nat.pow_le_pow_left (h a b ha hb hc) k
  have hh := endpoint_charge (k := k) (b := b) hm (by omega : 1 ≤ k) ha
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (H^(m-1))^t by positivity)
  calc
    _ = (H ^ ((m-1)*t))^k := by
      change (H ^ (powerIndex m k+1))^t * (H^(m-1))^t = _
      rw [← mul_pow,← pow_add,interval_index hm hk,← pow_mul,← pow_mul]
      ring
    _ ≤ _ := hu
    _ = (C*H)^k * ((rad b)^k * rad (form m a b)^k)^t := by
      rw [mul_pow,pow_right_comm (rad b * rad _) t k,mul_pow (rad b)]
    _ ≤ (C*H)^k * ((rad b)^k * (a * H^(m-1) * W^(k-1)))^t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) _)
    _ = _ := by
      change _ = (C*H)^k * ((rad b)^k * a * W^(k-1))^t * (H^(m-1))^t
      simp only [mul_pow]
      ring

end Steps.Spacing
