import Steps.CutDominance

/-! A single real threshold, independent of the set of new primes. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open DirichletCharacter

lemma error_small {S : Finset ℕ} {X : ℕ} {K : ℝ} {c : ℂ}
    (hc : c ≠ 0) (hx : 0 < X) (h : 2*K / ‖c‖ * overhead S ≤ (X:ℝ))
    {q : ℕ} (χ : DirichletCharacter ℂ q) (s w : ℂ) :
    modelError χ K w s S / (X:ℝ) ≤ ‖c‖/2 * ‖∏ p ∈ S, cutTerm χ s w p‖ := by
  rw [div_mul_eq_mul_div,(div_le_iff₀ (norm_pos_iff.mpr hc))] at h
  rw [modelError,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < (X:ℝ))).mpr
    (by linarith)) (norm_nonneg _)

theorem masked_nonzero {q N : ℕ} [NeZero q] {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1)
    (hN : LargeEnough s N) {χ : DirichletCharacter ℂ q} (hp : Prepared χ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ S : Finset ℕ, NewFactors q N S →
      ∀ X : ℕ, q ∣ X → B * overhead S ≤ (X:ℝ) →
        masked χ s S (radicalOf S * X) ≠ 0 := by
  obtain ⟨w,hw,A,c,hc,K,hK,h⟩ := prepared_expansion (NeZero.pos q) hp hl hr
  obtain ⟨L,hL⟩ := eventually_atTop.mp h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (dominant_factor χ hl hr hw hN A hc)
  let B : ℝ := max (max (max 1 L) M) (2*K / ‖c‖)
  have hlB : (L:ℝ) ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hmB : (M:ℝ) ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB : 1 ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨B,hB,fun S hS X hd hx hv => ?_⟩
  have ho := overhead_ge (S:=S) (fun i hi => (hS i hi).1)
  have hb : B ≤ (X:ℝ) := (le_mul_of_one_le_right (by linarith : 0 ≤ B) ho).trans hx
  have hX : 0 < X := by exact_mod_cast (show (0:ℝ) < X by linarith)
  have h1 := hM X (Nat.cast_le.mp (hmB.trans hb)) S hS
  have h2 := masked_bound χ hw hK hL hS hX (Nat.cast_le.mp (hlB.trans hb)) hd
  rw [hv,zero_sub,norm_neg] at h2
  have h3 : 2*K / ‖c‖ * overhead S ≤ (X:ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans ho)).trans hx
  exact (not_lt_of_ge (h2.trans (mul_le_mul_of_nonneg_right
    (error_small hc hX h3 χ s w) (norm_nonneg _)))) h1

end

end Steps.Inverse
