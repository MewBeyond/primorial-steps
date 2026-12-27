import Steps.SieveCarrier
import Steps.Shapes
import Mathlib.Algebra.GCDMonoid.Finset

/-! A uniform estimate for the difference between the block lcm and the forced factors. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b H : ℕ} {γ δ : ℝ}
variable {S D k g K : ℕ}
set_option exponentiation.threshold 60000

open Real

lemma weight_dvd (k m a b : ℕ) : weight k m a b ∣ (range m).lcm (fun i => a+i*b) := by
  apply prod_primes_dvd _ (fun _ h => (mem_filter.mp h).2.1.prime)
  intro p h
  obtain ⟨_,i,hi,hd,_⟩ := (mem_filter.mp h).2
  exact hd.trans (dvd_lcm (f := fun j => a+j*b) (mem_range.mpr hi))

lemma log_gap (hr : Ready L m N) (hD : 0 < D) (hS : 0 < S)
    (he : D^N ≤ S^N*m^(K*m)) :
    log D - log S ≤ ((K:ℝ)/gain L)*(m:ℝ)^(1-gain L) := by
  have hm : (0:ℝ) < m := by exact_mod_cast hr.length
  have hn : (0:ℝ) < N := by exact_mod_cast hr.pos
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have hh := Real.log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr he)
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_mul] at hh
  have hp := gain_pos L
  have hv := root_gain hr
  have hx : ((m:ℝ)^gain L)^2 ≤ N := by
    simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using pow_le_pow_left₀ (by positivity) hv 2
  apply le_of_mul_le_mul_right _ hn
  calc
    _ ≤ (K:ℝ)*m*log m := by linarith only [hh]
    _ ≤ (K:ℝ)*m*((m:ℝ)^gain L/gain L) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hm.le hp) (by positivity)
    _ = ((K:ℝ)/gain L)*(m:ℝ)^(1-gain L)*((m:ℝ)^gain L)^2 := by
      rw [Real.rpow_sub hm,Real.rpow_one]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

theorem logarithmic_saving (hγ : γ < 913/234) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
        (top m a b:ℝ) ≤ (m:ℝ)^γ → ∀ k ≥ 2,
        |log ((range m).lcm (fun i => a+i*b):ℕ) - log (weight k m a b)| ≤ C*(m:ℝ)^(1-δ) := by
  obtain ⟨L,_,hr⟩ := carrier_power hγ
  have hp := gain_pos L
  refine ⟨gain L,hp,(price L:ℝ)/gain L,by unfold price;positivity,?_⟩
  filter_upwards [hr] with m hm
  intro a b ha hb hc ht k hk
  let D := (range m).lcm (fun i => a+i*b)
  have hd : 0 < D := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun i _ => by dsimp;omega))
  have hs := weight_pos k m a b
  obtain ⟨M,hM,he,hu⟩ := hm.2 a b _ ha hb hc hs (weight_cover hk ha m b) ht
  have hd' : D ≤ M := Nat.le_of_dvd hM (lcm_dvd (fun i hi => he i (mem_range.mp hi)))
  have hle : (weight k m a b:ℝ) ≤ D := by exact_mod_cast Nat.le_of_dvd hd (weight_dvd _ _ _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) hle))]
  exact log_gap hm.1 hd hs ((Nat.pow_le_pow_left hd' _).trans hu)


end

end Steps.Sieve
