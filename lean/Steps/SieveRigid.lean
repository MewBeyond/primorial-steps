import Steps.SieveWitness

/-! Affine maps with few failures have strong simultaneous divisibility constraints. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}
variable {p r s t U : ℕ} {c : ℝ}

def affine (s t n : ℕ) := t+n*s

lemma affine_respects (s t b : ℕ) : Respects (affine s t) b := by
  intro x y he
  exact (he.mul_right s).add_left t

lemma affine_dvd (hp : p.Prime)
    (hf : ∀ r : ℕ, p^2 ∣ affine s t r → p^2 ∣ r) : p^2 ∣ t*s^2 := by
  by_cases hs : p ∣ s
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hs 2) _
  have hc := hp.coprime_iff_not_dvd.mpr hs
  obtain ⟨r,_,hr⟩ := Slope.slot (Nat.pow_pos hp.pos : 0 < p^2) (hc.pow_left 2) t
  exact dvd_mul_of_dvd_left ((Nat.dvd_add_left (dvd_mul_of_dvd_left (hf r hr) s)).mp hr) _

theorem affine_rigidity (hc : c < 679/1826) :
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, (U:ℝ) ≤ (X:ℝ)^c →
      ∀ s t : ℕ, 2*U^2*failures X (affine s t) < X →
        primorial U ^ 2 ∣ t*s^2 := by
  filter_upwards [local_obstruction hc] with X hh
  intro U hu s t h
  apply power_product (fun _ h => (mem_filter.mp h).2)
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have hl := Nat.le_of_lt_succ (mem_range.mp hp)
  apply affine_dvd he
  exact hh p he (le_trans (by exact_mod_cast hl) hu) _ (affine_respects s t _)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))) h)

def Forwards (X t : ℕ) := ∀ n : ℕ, 0 < n → n ≤ X → Squarefree n → Squarefree (t+n)

lemma no_failures (hf : Forwards X t) : failures X (affine 1 t) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro n hn
  obtain ⟨hn,hs,he⟩ := mem_filter.mp hn
  exact he (by simpa [affine] using hf n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hs)

theorem return_dvd (hc : c < 679/1826) :
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, (U:ℝ) ≤ (X:ℝ)^c →
      ∀ t : ℕ, Forwards X t → primorial U ^ 2 ∣ t := by
  filter_upwards [affine_rigidity hc,eventually_gt_atTop 0] with X hh hx
  intro U hu t hf
  simpa using hh U hu 1 t (by rw [no_failures hf, mul_zero];exact hx)


end

end Steps.Sieve
