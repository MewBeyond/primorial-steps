import Steps.APEstimate
import Steps.PowerGap
import Steps.RootEstimate

/-! The prime estimate follows from a zero-free strip at the same modulus. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse Steps.Slope

lemma absorb (C : ℝ) {α β : ℝ} (h : β < α) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^β ≤ (n:ℝ)^α := by
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0 : ℕ)] with n hn hp
  have he : C * (n:ℝ)^(-(α-β)) < 1 := hn
  have hm := mul_le_mul_of_nonneg_right he.le (by positivity : 0 ≤ (n:ℝ)^α)
  rw [mul_assoc,← Real.rpow_add (by positivity),show -(α-β)+α = β by ring,one_mul] at hm
  exact hm

theorem right_prime_estimate {τ : Line} {q : ℕ} [NeZero q] (h : RightOf τ q) :
    EstimateAt τ q := by
  intro α hα
  obtain ⟨β,hβ,hb⟩ := exists_between (lt_min hα τ.property.2)
  obtain ⟨ha,hu⟩ := lt_min_iff.mp hb
  obtain ⟨C,_,hC⟩ := class_error hβ hu.le h
  have hp := phi_pos (NeZero.pos q)
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  filter_upwards [absorb (phi q * (2*Real.log 4) + C) ha,
    eventually_ge_atTop 8] with n hn h8 r hr
  have hsq : Real.sqrt n ≤ (n:ℝ)^β := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (τ.property.1.trans hβ.le)
  have hv := power_gap q r h8
  have hw := hC n (by omega) r hr
  have hm := abs_sub_le (phi q * mass (primes q r 1 n)) (phi q * piece q r 1 n) (n:ℝ)
  rw [← mul_sub,abs_mul,abs_of_pos hp] at hm
  refine hm.trans ((add_le_add (mul_le_mul_of_nonneg_left hv hp.le) hw).trans ?_)
  refine le_trans ?_ hn
  rw [add_mul,mul_assoc (phi q)]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq
    (by positivity)) hp.le) le_rfl

end

end Steps.Contour
