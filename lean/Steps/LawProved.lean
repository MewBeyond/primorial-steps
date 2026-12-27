import Steps.LawResidue
import Steps.RootTransfer

/-! The prime number theorem at any fixed positive level, with no rate asserted. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse Steps.Slope Steps.Contour

lemma negligible_sqrt (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * Real.sqrt n ≤ ε * n := by
  filter_upwards [absorb (C/ε) (show (1:ℝ)/2 < 1 by norm_num)] with n hn
  rw [← Real.sqrt_eq_rpow,Real.rpow_one,div_mul_eq_mul_div,div_le_iff₀ he,mul_comm _ ε] at hn
  exact hn

theorem fixed {q : ℕ} (hq : 0 < q) : Law q := by
  haveI : NeZero q := ⟨hq.ne'⟩
  intro ε he
  apply eventually_atTop.1
  have hp := phi_pos hq
  filter_upwards [negligible_sqrt (phi q*(2*Real.log 4)) (half_pos he),
    fixed_classes (q:=q) (half_pos he),eventually_ge_atTop (8:ℕ)] with n hv hm h8 r hr
  have ht := abs_sub_le (phi q * mass (primes q r 1 n)) (phi q * piece q r 1 n) (n:ℝ)
  rw [← mul_sub,abs_mul,abs_of_pos hp] at ht
  rw [mul_assoc (phi q)] at hv
  exact ht.trans ((add_le_add ((mul_le_mul_of_nonneg_left (power_gap q r h8) hp.le).trans hv)
    (hm r hr)).trans (le_of_eq (by ring)))

end

end Steps.PrimeLaw
