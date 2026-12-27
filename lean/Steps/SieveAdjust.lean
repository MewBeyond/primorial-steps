import Steps.SieveInitial
import Steps.SieveResidueRep

/-! Absorbing the endpoints uniformly, including an admissible common divisor. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b g X : ℕ} {α β γ δ : ℝ}

def saving : ℝ := gain 50000/2

lemma saving_bounds : 0 < saving ∧ saving ≤ 1/2 := by
  unfold saving gain
  norm_num

lemma first_divisors :
    ∀ᶠ m : ℕ in atTop, ∀ g : ℕ, 0 < g → g ≤ m^4 →
      (g.divisors.card:ℝ) ≤ (m:ℝ)^(1-saving) := by
  filter_upwards [fourth_limit 4 1,eventually_ge_atTop 1] with m h hm
  intro g hg hu
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hv : g.divisors.card^2 ≤ m := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (h m (Nat.le_self_pow (by decide) _) g hg hu)
  have hh : (g.divisors.card:ℝ) ≤ Real.sqrt m :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hv)
  rw [Real.sqrt_eq_rpow] at hh
  exact hh.trans (Real.rpow_le_rpow_of_exponent_le hp (by linarith [saving_bounds.2]))

lemma common_upper (b : ℕ) (hg : Squarefree g) : |commonDensity b g| ≤ 2 := by
  have h := density_bounds (g*b)
  have h' := factor_bounds b hg
  rw [commonDensity,abs_mul,abs_of_nonneg (by linarith : 0 ≤ density (g*b)),abs_of_nonneg h'.1]
  exact (mul_le_mul h.2 h'.2.1 h'.1 (by norm_num)).trans_eq (mul_one _)

lemma first_adjusted :
    ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, 0 < a → a ≤ b →
      (b:ℝ) ≤ (m:ℝ)^(145003/50001:ℝ) → Squarefree (a.gcd b) →
      ∀ z : ℝ, |(m:ℝ)-z| ≤ 1 →
      |(number m a b:ℝ)-z*commonDensity (b/a.gcd b) (a.gcd b)| * (a.gcd b).divisors.card ≤
        ((Box.cost 50000:ℝ)+5)*(m:ℝ)^(1-saving) := by
  filter_upwards [first_common 4,first_divisors,eventually_ge_atTop 1] with m h hd hm
  intro a b ha hb hh hs z hz
  let g := a.gcd b
  let A := a/g
  let B := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have he : g*A=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hf : g*B=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hA : 0 < A := Nat.pos_of_mul_pos_left (by omega : 0 < g*A)
  have hB : (B:ℝ) ≤ (m:ℝ)^(145003/50001:ℝ) :=
    le_trans (by exact_mod_cast Nat.div_le_self b g) hh
  have hu : g ≤ m^4 := by
    have hv := hh.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm)
      (show (145003/50001:ℝ) ≤ (4:ℕ) by norm_num))
    rw [Real.rpow_natCast] at hv
    exact (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)).trans (hb.trans (by exact_mod_cast hv))
  have hc := h A B g hA (Nat.div_le_div_right hb) (Nat.coprime_div_gcd_div_gcd hg) hB hs hu
  unfold commonError at hc
  rw [he,hf] at hc
  have hx : |(m:ℝ)*commonDensity B g-z*commonDensity B g| ≤ 2 := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_mul hz (common_upper _ hs) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (mul_le_mul_of_nonneg_right (abs_sub_le _ ((m:ℝ)*commonDensity B g) _)
    (Nat.cast_nonneg (α:=ℝ) g.divisors.card)).trans ?_
  rw [add_mul]
  exact (add_le_add hc (mul_le_mul hx (hd g hg hu) (by positivity) (by norm_num))).trans_eq
    (by unfold saving;ring)


end

end Steps.Sieve
