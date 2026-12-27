import Steps.FullParts

/-! The familiar conditional upper bound, retaining the step radical. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma rad_piece {x y : ℕ} (hx : 0 < x) : rad (x*y) ∣ rad x*y := by
  apply prod_primes_dvd _ (fun _ h => (prime_of_mem_primeFactors h).prime)
  intro p h
  have hp := prime_of_mem_primeFactors h
  rcases hp.dvd_mul.mp (dvd_of_mem_primeFactors h) with hd|hd
  · exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ (show p ∈ x.primeFactors from
      mem_primeFactors.mpr ⟨hp,hd,hx.ne'⟩)) _
  exact dvd_mul_of_dvd_right hd _

lemma rad_part_bound {k x d : ℕ} (hk : 1 ≤ k) (hx : 0 < x)
    (hd : Full k d) (h : d ∣ x) : rad x^k*d^(k-1) ≤ x^k := by
  obtain ⟨y,rfl⟩ := h
  have hy := Nat.pos_of_mul_pos_left hx
  have hp : rad d^k ∣ d := power_product (s := d.primeFactors)
    (fun _ h => prime_of_mem_primeFactors h)
    (fun _ h => hd.2 _ (prime_of_mem_primeFactors h) (dvd_of_mem_primeFactors h))
  have hh := Nat.le_of_dvd (Nat.mul_pos (rad_pos _) hy) (rad_piece hd.1)
  calc
    _ ≤ (rad d*y)^k*d^(k-1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
    _ ≤ d*y^k*d^(k-1) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_dvd hd.1 hp))
    _ = _ := by rw [mul_right_comm,← pow_succ',show (k-1).succ = k by omega,mul_pow]

theorem full_limit {m k a b C t d : ℕ}
    (hm : 2 ≤ m) (hk : 2 ≤ k) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (h : Pack.RadicalMarks m t C) (hf : Full k d) (hd : d ∣ form m a b) :
    d^((k-1)*t) ≤ (C*top m a b)^k * (rad b * top m a b)^(k*t) := by
  let H := top m a b
  let F := form m a b
  have hp : 0 < H := by unfold H top;omega
  have hF : 0 < F := prod_pos fun _ _ => by omega
  have hu : F ≤ H^m := by
    rw [show H^m = ∏ _ ∈ range m, H by rw [prod_const,card_range]]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hi => term_le (mem_range.mp hi))
  have hv := (rad_part_bound (by omega) hF hf hd).trans (Nat.pow_le_pow_left hu k)
  have h₁ := Nat.pow_le_pow_left (h a b ha hb hc) k
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (H^((m-1)*t))^k by positivity)
  calc
    _ ≤ (C*H*(rad b*rad F)^t)^k * d^((k-1)*t) := Nat.mul_le_mul_right _ h₁
    _ = (C*H)^k * (rad b)^(k*t)*((rad F^k*d^(k-1))^t) := by
      simp only [mul_pow,pow_mul]
      rw [pow_right_comm (rad b) t k,pow_right_comm (rad F) t k]
      ring
    _ ≤ (C*H)^k * (rad b)^(k*t)*(((H^m)^k)^t) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
    _ = _ := by
      change _ = _ * ((C*H)^k*(rad b*H)^(k*t))
      have hh : ((H^m)^k)^t = (H^((m-1)*t))^k*H^(k*t) := by
        rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
        congr 1
        have : m-1+1=m := by omega
        nlinarith only [congrArg (fun i : ℕ => i*k*t) this]
      rw [hh,mul_pow (rad b) H]
      ring

end Steps.Spacing
