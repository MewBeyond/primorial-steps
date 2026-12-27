import Steps.SieveAdmissible

/-! An unconditional bound for the least squarefree representative of every admissible class. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}

theorem representative {κ : ℝ} (hκ : 913/679 < κ) :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℕ,
      (∃ n : ℕ, 0 < n ∧ (n:ℝ) < (b:ℝ)^κ ∧ n ≡ a [MOD b] ∧ Squarefree n) ↔
        Squarefree (a.gcd b) := by
  let s := (913/679+κ)/2
  have h₁ : 913/679 < s := by unfold s;linarith
  have h₂ : 0 < κ-s := by unfold s;linarith
  have hs : 0 < s := by linarith
  have hα : s⁻¹ < 679/913 := by rw [← one_div,div_lt_iff₀ hs];linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 (admissible hα)
  filter_upwards [eventually_ge_atTop 1,(go_up h₂).eventually (eventually_gt_atTop 2),
    (go_up hs).eventually (eventually_ge_atTop (M:ℝ))] with b hb he hm
  intro a
  constructor
  · rintro ⟨_,_,_,h,hf⟩
    exact necessary h hf
  intro hg
  let X := ⌈(b:ℝ)^s⌉₊
  have hl : (b:ℝ)^s ≤ X := Nat.le_ceil _
  have hp : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hx : M ≤ X := by exact_mod_cast hm.trans hl
  have hu : (X:ℝ) < (b:ℝ)^κ := by
    have hy : 1 ≤ (b:ℝ)^s := Real.one_le_rpow hp hs.le
    calc
      _ < (b:ℝ)^s+1 := Nat.ceil_lt_add_one (by positivity)
      _ ≤ 2*(b:ℝ)^s := by linarith
      _ < (b:ℝ)^(κ-s)*(b:ℝ)^s := mul_lt_mul_of_pos_right he (by linarith)
      _ = _ := by rw [← Real.rpow_add (by linarith : (0:ℝ) < b),sub_add_cancel]
  have hv : (b:ℝ) ≤ (X:ℝ)^s⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hs).mpr hl
  obtain ⟨n,hn,hy,h,hf⟩ := (hM X hx b hb hv a).mpr hg
  exact ⟨n,hn,lt_of_le_of_lt (by exact_mod_cast hy) hu,h,hf⟩


end

end Steps.Sieve
