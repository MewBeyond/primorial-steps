import Steps.SieveHeight
import Steps.SieveThird
import Steps.SecondMinimum

/-! The entire second window in the extended height range, with no external input. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m n k a b g u d q K : ℕ} {γ : ℝ}

set_option exponentiation.threshold 4096

def NotDividing (γ : ℝ) (k m d : ℕ) :=
  0 < d ∧ ∃ u : ℕ, 0 < u ∧ Progression k m u d ∧ ¬d ∣ u ∧ Low γ m u d

lemma second_budget (hm : 2^33 ≤ m) (hp : PrimeTest m) (hk : 2 ≤ k) :
    secondWindow m ^ k * 2 ≤ (32^m)^k := by
  rw [show 32 = 16*2 by decide,mul_pow,mul_pow]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left (second_upper hm hp) _) ?_
  exact (Nat.le_self_pow (by omega : m ≠ 0) 2).trans (Nat.le_self_pow (by omega) _)

theorem extended_second (hl : 2 ≤ γ) (hγ : γ < 913/234) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≥ 2, ∀ u d : ℕ, 0 < u → 0 < d →
      d ≤ secondWindow m ^ k * 2 →
      (Progression k m u d ∧ ¬d ∣ u ∧ Low γ m u d ↔ OddForm k m u d) := by
  filter_upwards [height_reduction 32 hl hγ,eventually_ge_atTop (2^33),eventual_test]
    with m hh hm hp
  intro k hk u d hu hd hw
  have he := hh k hk u d hu hd (hw.trans (second_budget hm hp hk))
  refine Iff.trans ?_ (second_low hk hm hp hu hd hw)
  tauto

theorem extended_second_minimum (hl : 2 ≤ γ) (hγ : γ < 913/234) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≥ 2,
      IsLeast {d : ℕ | NotDividing γ k m d} (oddScale m k * 2) := by
  filter_upwards [extended_second hl hγ,eventually_ge_atTop (2^33),eventual_test]
    with m hh hm hp
  intro k hk
  obtain ⟨⟨hd,u,hu,hf,hnd,ht⟩,he⟩ := second_minimum_low hk hm hp
  refine ⟨⟨hd,u,hu,hf,hnd,from_low (by omega) hl ht⟩,?_⟩
  rintro d ⟨hd,u,hu,hf,hnd,ht⟩
  rcases le_or_gt d (secondWindow m ^ k * 2) with hw|hw
  · exact he (show LowNondiv k m d from ⟨hd,u,hu,odd_form_sound hk (by omega)
      ((hh k hk u d hu hd hw).mp ⟨hf,hnd,ht⟩)⟩)
  exact (second_in_window m k).trans hw.le


end

end Steps.Sieve
