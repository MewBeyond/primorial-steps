import Steps.SieveAdjust

/-! Uniform distribution for every admissible residue, measured relative to its density. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b g X : ℕ} {α β γ δ : ℝ}

def exponent : ℝ := (50001/195004)*saving

def constant : ℝ := 2*((Box.cost 50000:ℝ)+5)

lemma exponent_pos : 0 < exponent := mul_pos (by norm_num) saving_bounds.1

lemma constant_pos : 0 < constant := by unfold constant;positivity

lemma step_from_range (hX : 1 ≤ X) (hα : α < 145003/195004)
    (hb : (b:ℝ) ≤ (X:ℝ)^α) (hl : (X:ℝ)^(50001/195004:ℝ) ≤ m) :
    (b:ℝ) ≤ (m:ℝ)^(145003/50001:ℝ) := by
  have hh : (1:ℝ) ≤ X := by exact_mod_cast hX
  refine (hb.trans (Real.rpow_le_rpow_of_exponent_le hh hα.le)).trans ?_
  have hv := Real.rpow_le_rpow (by positivity) hl (show (0:ℝ) ≤ 145003/50001 by norm_num)
  rw [← Real.rpow_mul (by positivity),show (50001/195004:ℝ)*(145003/50001)=145003/195004
    by norm_num] at hv
  exact hv

theorem all_classes (hα : α < 145003/195004) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (X:ℝ)^α →
      ∀ a : ℕ, Squarefree (a.gcd b) →
        |(below X a b:ℝ)-((X:ℝ)/b)*commonDensity (b/a.gcd b) (a.gcd b)| *
          (a.gcd b).divisors.card ≤ constant*((X:ℝ)^(1-exponent)/b) := by
  have hs : 0 < 1-α-50001/195004 := by linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 first_adjusted
  filter_upwards [eventually_ge_atTop 1,(go_up hs).eventually (eventually_ge_atTop 2),
    (go_up (show (0:ℝ) < 50001/195004 by norm_num)).eventually (eventually_ge_atTop (M:ℝ))]
    with X hX hx hy
  intro b hp hb a ha
  obtain ⟨r,hr,ht,he⟩ := residue_rep hp a
  obtain ⟨hl,hu⟩ := range_lengths hr ht (by linarith) hX hb hx
  have hm : M ≤ len X r b := by exact_mod_cast hy.trans hu
  obtain ⟨h1,_,h3⟩ := compare_len hr ht hl
  have hz := hM _ hm r b hr ht (step_from_range hX hα hb hu) (by rwa [he.gcd_eq]) _ h1
  rw [← below_eq X hr ht (ht.trans hl),same_below X he,he.gcd_eq] at hz
  exact hz.trans ((mul_le_mul_of_nonneg_left (interval_bound saving_bounds.1 hX hu h3)
    (by positivity)).trans_eq (by unfold exponent constant;ring))


end

end Steps.Sieve
