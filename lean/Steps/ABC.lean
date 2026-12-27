import Steps.Difference

/-! A second route, starting only from an ordinary integer abc inequality. -/

namespace Steps

open Nat Finset

/-- Integer abc at epsilon 1/511, with the multiplier already raised to 511. -/
def IntegerABC (K : ℕ) : Prop :=
  ∀ a c : ℕ, 0 < a → 0 < c → a.Coprime c →
    (a + c) ^ 511 ≤ K * rad (a * c * (a + c)) ^ 512

namespace Diff

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

lemma support_dvd {a b F y D g r n : ℕ} (hf : 0 < F)
    (ha : g * a * (g * b) ∣ F ^ r) (hd : g * (b - a) = y ^ n * D) :
    rad (a * (b - a) * b) ∣ rad F * (y * D) := by
  apply prod_primes_dvd _ (fun _ h => (prime_of_mem_primeFactors h).prime)
  intro p ht
  have h := prime_of_mem_primeFactors ht
  have hu := dvd_of_mem_primeFactors ht
  have aux (hv : p ∣ g * a * (g * b)) : p ∣ rad F * (y * D) := by
    have hx := h.dvd_of_dvd_pow (dvd_trans hv ha)
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ (show p ∈ F.primeFactors from
      Nat.mem_primeFactors.mpr ⟨h, hx, hf.ne'⟩)) _
  rcases h.dvd_mul.mp hu with hu | hu
  · rcases h.dvd_mul.mp hu with hu | hu
    · exact aux (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu _) _)
    · have hh : p ∣ y ^ n * D := hd ▸ dvd_mul_of_dvd_right hu g
      apply dvd_mul_of_dvd_right
      rcases h.dvd_mul.mp hh with hh | hh
      · exact dvd_mul_of_dvd_left (h.dvd_of_dvd_pow hh) _
      · exact dvd_mul_of_dvd_right hh _
  · exact aux (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hu _) _)

/-- Integer abc with a known factor of the difference, retaining one factor K. -/
theorem exact_difference {A B F y K D r n : ℕ} (habc : IntegerABC K)
    (hA : 0 < A) (hf : 0 < F) (hy : 0 < y) (hd : 0 < D)
    (hs : A * B ∣ F ^ r) (he : A + y ^ n * D = B) :
    B ^ 511 ≤ (A.gcd B) ^ 511 * (K * (rad F * (y * D)) ^ 512) := by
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
  have hr := support_dvd (a := a) (b := b) (r := r) hf (by rwa [hga, hgb]) hdiff
  have hr' := Nat.le_of_dvd (Nat.mul_pos (rad_pos F) (Nat.mul_pos hy hd)) hr
  calc
    _ = g ^ 511 * b ^ 511 := by rw [← mul_pow, hgb]
    _ ≤ _ := Nat.mul_le_mul_left _ (hpow.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr' _)))

private lemma bound_larger {A B F y K G L U V : ℕ} (hk : 0 < K) (habc : IntegerABC K)
    (hA : 0 < A) (hB : 0 < B) (hf : 0 < F) (hy : 0 < y) (hl : 0 < L)
    (hg : A.gcd B ≤ G) (hs : A * B ∣ F ^ 512)
    (he : A + y ^ 10 * V = B + y ^ 10 * U) (hv : V ≤ L) (hab : A ≤ B) :
    B ^ 511 ≤ (K * G * (rad F * (y * L))) ^ 512 := by
  have hp := Nat.gcd_pos_of_pos_left B hA
  rcases eq_or_lt_of_le hab with h | h
  · subst A
    rw [Nat.gcd_self] at hg
    have hb := hg.trans (Nat.le_mul_of_pos_left _ hk)
    have ht := hb.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (rad_pos F) (Nat.mul_pos hy hl)))
    exact (Nat.pow_le_pow_right hB (by decide : 511 ≤ 512)).trans (Nat.pow_le_pow_left ht _)
  have huv : U < V := Nat.lt_of_mul_lt_mul_left
    (show y ^ 10 * U < y ^ 10 * V by omega)
  have hdiff : A + y ^ 10 * (V - U) = B := by rw [Nat.mul_sub_left_distrib]; omega
  have ht := exact_difference habc hA hf hy (Nat.sub_pos_of_lt huv) hs hdiff
  have hr := Nat.mul_le_mul_left (rad F) (Nat.mul_le_mul_left y ((Nat.sub_le V U).trans hv))
  have hk' : K ≤ K ^ 512 := by
    simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 512)
  refine ht.trans ?_
  have hg' := (Nat.pow_le_pow_left hg 511).trans
    (Nat.pow_le_pow_right (hp.trans_le hg) (by decide : 511 ≤ 512))
  exact (Nat.mul_le_mul hg' (Nat.mul_le_mul hk' (Nat.pow_le_pow_left hr _))).trans
    (by rw [← mul_assoc, mul_comm (G ^ 512), ← mul_pow, ← mul_pow])

/-- The explicit loss in passing from integer abc to the eleven-point estimate. -/
def cost (K : ℕ) : ℕ := 11 ^ 511 * (K * (Nat.factorial 10) ^ 512) * base

theorem marked11 {K : ℕ} (hk : 0 < K) (habc : IntegerABC K) : Marked 11 8 (cost K) := by
  intro x y hy hyx hxy
  let z := top 11 x y
  let F := ∏ i ∈ range 11, (x + i * y)
  let A := Pack.form left x y
  let B := Pack.form right x y
  let G := (Nat.factorial 10) ^ 512
  have hx : 0 < x := hy.trans_le hyx
  have hz : x ≤ z := Nat.le_add_right _ _
  have hz' : z ≤ 11 * x := by unfold z top; omega
  have hp := hx.trans_le hz
  have hf : 0 < F := prod_pos fun _ _ => by omega
  have ha : x ^ 512 ≤ A := left_length ▸ form_ge left x y
  have hb : x ^ 512 ≤ B := right_length ▸ form_ge right x y
  have hA := (Nat.pow_pos hx).trans_le ha
  have hB := (Nat.pow_pos hx).trans_le hb
  obtain ⟨hg, hs⟩ := support hx hxy
  obtain ⟨U, V, hu, hv, he⟩ := difference hz (hyx.trans hz)
  have hl : 0 < base * z ^ 502 := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hp)
  have h : (x ^ 512) ^ 511 ≤ (K * G * (rad F * (y * (base * z ^ 502)))) ^ 512 := by
    rcases le_total A B with hab | hab
    · exact (Nat.pow_le_pow_left hb _).trans (bound_larger hk habc hA hB hf hy hl hg hs he hv hab)
    · rw [Nat.gcd_comm] at hg
      rw [mul_comm] at hs
      exact (Nat.pow_le_pow_left ha _).trans (bound_larger hk habc hB hA hf hy hl hg hs he.symm hu hab)
  rw [pow_right_comm] at h
  have hu' := (Nat.pow_le_pow_iff_left (by decide : 512 ≠ 0)).mp h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hp : 0 < z ^ 503)
  calc
    _ = z ^ 511 := (pow_add z 8 503).symm
    _ ≤ (11 * x) ^ 511 := Nat.pow_le_pow_left hz' _
    _ = 11 ^ 511 * x ^ 511 := mul_pow _ _ _
    _ ≤ 11 ^ 511 * (K * G * (rad F * (y * (base * z ^ 502)))) := Nat.mul_le_mul_left _ hu'
    _ ≤ 11 ^ 511 * (K * G * (rad F * (z * (base * z ^ 502)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (hyx.trans hz))))
    _ = cost K * rad F * z ^ 503 := by
      rw [show z ^ 503 = z * z ^ 502 from pow_succ' z 502, cost]
      unfold G
      ac_rfl

end Diff
end Steps
