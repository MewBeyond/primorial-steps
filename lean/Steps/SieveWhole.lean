import Steps.SieveCommon

/-! Existence on a long progression with arbitrary start and common divisor. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}

theorem whole_fraction (hβ : 234/913 < β) :
    ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b →
      (top m a b:ℝ)^β ≤ m → Squarefree (a.gcd b) → m ≤ 2 * number m a b * (a.gcd b).divisors.card := by
  have hβ' : 0 < β := by linarith
  have hγ : β⁻¹ < 913/234 := by rw [← one_div,div_lt_iff₀ hβ'];linarith
  filter_upwards [common_fraction 4 hγ,eventually_ge_atTop 1] with m hm hp
  intro a b ha hb hh hs
  let g := a.gcd b
  let A := a/g
  let B := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have he : g*A=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hf : g*B=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hA : 0 < A := Nat.pos_of_mul_pos_left (by omega : 0 < g*A)
  have hB : 0 < B := Nat.pos_of_mul_pos_left (by omega : 0 < g*B)
  have hv : (top m a b:ℝ) ≤ (m:ℝ)^β⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hβ').mpr hh
  have hu : top m A B ≤ top m a b := by
    unfold top
    exact Nat.add_le_add (Nat.div_le_self a g) (Nat.mul_le_mul_left _ (Nat.div_le_self b g))
  have hw : g ≤ m^4 := by
    have ht : g ≤ top m a b := (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)).trans
      (Nat.le_add_right _ _)
    have hz := hv.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp)
      (show β⁻¹ ≤ (4:ℕ) by push_cast;linarith))
    rw [Real.rpow_natCast] at hz
    exact ht.trans (by exact_mod_cast hz)
  have hc := hm A B g hA hB (Nat.coprime_div_gcd_div_gcd hg)
    (le_trans (by exact_mod_cast hu) hv) hs hw
  rwa [he,hf] at hc


end

end Steps.Sieve
