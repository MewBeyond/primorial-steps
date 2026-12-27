import Steps.PrimeOrder

/-! Certificates for initial intervals of composite moduli. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


def Beaten (b : ℕ) : Prop := ∃ q : ℕ, q.Prime ∧ b ≤ q ∧ rate q < rate b

lemma least_factor {b : ℕ} (hb : 2 ≤ b) (hn : ¬ b.Prime) :
    b.minFac.Prime ∧ b.minFac ≤ b.sqrt :=
  ⟨Nat.minFac_prime (by omega),Nat.le_sqrt.mpr
    (by rw [← sq];exact Nat.minFac_sq_le_self (by omega) hn)⟩

lemma sqrt_gain {b j : ℕ} (hb : 2 ≤ b) (hn : ¬ b.Prime) (hj : b < (j+1)^2) :
    harm b + avg j ≤ rate b := by
  obtain ⟨hp,hp'⟩ := least_factor hb hn
  have hh : b.minFac ≤ j := Nat.le_of_lt_succ (hp'.trans_lt (Nat.sqrt_lt'.mpr hj))
  exact (add_le_add_left (avg_anti hp.two_le hh) _).trans
    (factor_bound (by omega) hp (Nat.minFac_dvd b))

lemma short_interval {b : ℕ} (hb : 2 ≤ b) (hn : ¬ b.Prime) (l r j k q : ℕ)
    (hl : l ≤ b ∧ b ≤ r)
    (hu : 2 ≤ l ∧ r < (j+1)^2 ∧ r ≤ 2^k ∧ r ≤ q ∧ q.Prime)
    (hx : ((q:ℝ)-l)/l + 7*k/(10*((l:ℝ)-1)) < avg j) : Beaten b := by
  obtain ⟨h₂,hj,hk,hq,hq'⟩ := hu
  have hl' : (l:ℝ) ≤ b := by exact_mod_cast hl.1
  have hq₁ : (b:ℝ) ≤ q := by exact_mod_cast hl.2.trans hq
  have hb' := sub_pos.mpr (two_cast hb)
  have hl₁ := sub_pos.mpr (two_cast h₂)
  have hk' : (b:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hl.2.trans hk
  have ht := Real.log_le_log (by positivity) hk'
  rw [Real.log_pow] at ht
  have hz : Real.log b ≤ 7*k/10 := by
    have hm := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) k)
    linarith only [hm,ht,Nat.cast_nonneg (α := ℝ) k]
  have he : ((q:ℝ)-b)/b ≤ ((q:ℝ)-l)/l := by
    apply le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hq₁) (by positivity) hl')
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hf : Real.log b / ((b:ℝ)-1) ≤ 7*k/(10*((l:ℝ)-1)) := by
    apply le_trans (div_le_div_of_nonneg_right hz hb'.le)
    rw [← div_div]
    exact div_le_div_of_nonneg_left (by positivity) hl₁ (by linarith)
  refine ⟨q,hq',hl.2.trans hq,?_⟩
  exact lt_of_le_of_lt (prime_upper hb hq' (hl.2.trans hq))
    (lt_of_lt_of_le (by linarith only [hx,he,hf] : harm b + ((q:ℝ)-b)/b +
      Real.log b / ((b:ℝ)-1) < harm b + avg j)
      (sqrt_gain hb hn (hl.2.trans_lt hj)))

end Steps.Slope
