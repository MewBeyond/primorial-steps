import Steps.SieveReal

/-! The small carrier and the large-root tail together have a power saving in logarithmic size. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b H : ℕ} {γ δ : ℝ}
variable {S D k g K : ℕ}
set_option exponentiation.threshold 1024

def price (L : ℕ) := 8 + 4*Box.cost L

lemma cut_height (hn : 2 ≤ N) (hm : N ≤ m) (hh : N^500*H^13 ≤ m^43) :
    H ≤ (m/N)^4 := by
  have hp : 0 < N := by omega
  have hr := Nat.div_pos hm hp
  have ht : m ≤ m/N*N^2 := by
    have h := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (m/N))
    rw [sq,← mul_assoc]
    exact h.le.trans (Nat.mul_le_mul_right _ (by nlinarith))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hp : 0 < N^8)
  apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
  calc
    _ = N^104*H^13 := by rw [mul_pow,← pow_mul]
    _ ≤ N^500*H^13 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))
    _ ≤ m^43 := hh
    _ ≤ m^52 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ (m/N*N^2)^52 := Nat.pow_le_pow_left ht _
    _ = _ := by rw [mul_comm (m/N),mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]

lemma cost_estimate {R B Z e C : ℕ} (hm : 4 ≤ m) (hR : R*N ≤ m) (he : e*N ≤ C*m)
    (hb : B ≤ 4^R) (hz : Z ≤ (m^4)^e) :
    (S*B^8*Z)^N ≤ S^N*m^((8+4*C)*m) := by
  have hu : (B^8)^N ≤ m^(8*m) := by
    refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left
      (hb.trans (Nat.pow_le_pow_left hm R)) 8) N).trans ?_
    rw [← pow_mul,← pow_mul,mul_left_comm R 8 N]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hR)
  have hv : Z^N ≤ m^(4*C*m) := by
    refine (Nat.pow_le_pow_left hz N).trans ?_
    rw [← pow_mul,← pow_mul,mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ he)
  rw [mul_pow,mul_pow,mul_assoc,add_mul,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hv)


end

end Steps.Sieve
