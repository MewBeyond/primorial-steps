import Steps.SieveCollapse
import Steps.Shapes

/-! Unconditional reduction of every fixed exponential step budget to the quadratic range. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m n k a b g u d q K : ℕ} {γ : ℝ}

set_option exponentiation.threshold 4096

def Low (γ : ℝ) (m u d : ℕ) :=
  (top m (u/u.gcd d) (d/u.gcd d):ℝ) ≤ (m:ℝ)^γ

lemma from_low (hm : 1 ≤ m) (hl : 2 ≤ γ) (h : ReducedCap m u d) : Low γ m u d := by
  have hh : (2:ℕ) ≤ γ := by simpa using hl
  exact le_trans (by rw [Real.rpow_natCast];exact_mod_cast h)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) hh)

theorem height_reduction (K : ℕ) (hl : 2 ≤ γ) (hγ : γ < 913/234) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≥ 2, ∀ u d : ℕ, 0 < u → 0 < d → d ≤ (K^m)^k →
      (Progression k m u d ∧ Low γ m u d ↔ Progression k m u d ∧ ReducedCap m u d) := by
  filter_upwards [bounded K hγ,eventually_ge_atTop 2] with m hc hm
  intro k hk u d hu hd hw
  refine and_congr_right fun hf => ⟨?_,from_low (by omega) hl⟩
  intro h
  let g := u.gcd d
  let a := u/g
  let b := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have he : g*a=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u d)
  have he' : g*b=d := Nat.mul_div_cancel' (Nat.gcd_dvd_right u d)
  have ha : 0 < a := Nat.pos_of_mul_pos_left (by omega : 0 < g*a)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (by omega : 0 < g*b)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have ht := (shape_iff (k:=k) hm ha hab hg).mp (by rwa [he,he'])
  have hy : weight k m a b ≤ K^m :=
    (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp ((Nat.le_of_dvd hg ht.2).trans
      ((Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)).trans hw))
  exact hc a b _ ha hb hab (weight_pos _ _ _ _) (weight_cover hk ha m b) hy h


end

end Steps.Sieve
