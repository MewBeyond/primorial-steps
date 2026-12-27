import Steps.SieveExact

/-! Transfer the arbitrary-start estimate to all residue classes up to the new exponent. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section
open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}

theorem long_adjusted (hβ : 234/913 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, 0 < a → a ≤ b →
        (top m a b:ℝ)^β ≤ m → Squarefree (a.gcd b) →
        ∀ z : ℝ, |(m:ℝ)-z| ≤ 1 →
        |(number m a b:ℝ)-z*commonDensity (b/a.gcd b) (a.gcd b)| * (a.gcd b).divisors.card ≤
          C*(m:ℝ)^(1-δ) := by
  obtain ⟨δ,hd,C,hC,h⟩ := long_common hβ
  have hp : 0 < β := by linarith
  refine ⟨min δ saving,lt_min hd saving_bounds.1,C+2,by positivity,?_⟩
  filter_upwards [h,first_divisors,eventually_ge_atTop 1] with m he hd' hm
  intro a b ha hb hh hs z hz
  let g := a.gcd b
  let A := a/g
  let B := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have he₁ : g*A=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have he₂ : g*B=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hA : 0 < A := Nat.pos_of_mul_pos_left (by omega : 0 < g*A)
  have hB : 0 < B := hA.trans_le (Nat.div_le_div_right hb)
  have htop : g*top m A B = top m a b := by
    unfold top
    rw [mul_add,he₁,mul_left_comm,he₂]
  have hg' : ((g:ℝ)*top m A B)^β ≤ m := by
    rw [← Nat.cast_mul,htop]
    exact hh
  have hc := he A B g hA hB (Nat.coprime_div_gcd_div_gcd hg) hg' hs
  unfold commonError at hc
  rw [he₁,he₂] at hc
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu : g ≤ m^4 := by
    have hv : (top m a b:ℝ) ≤ (m:ℝ)^β⁻¹ :=
      (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hp).mpr hh
    have h₄ := hv.trans (Real.rpow_le_rpow_of_exponent_le hm'
      (show β⁻¹ ≤ (4:ℕ) by rw [← one_div,div_le_iff₀ hp];push_cast;linarith))
    rw [Real.rpow_natCast] at h₄
    exact (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)).trans
      ((Nat.le_add_right _ _).trans (by exact_mod_cast h₄ : top m a b ≤ m^4))
  have hx : |(m:ℝ)*commonDensity B g-z*commonDensity B g| ≤ 2 := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_mul hz (common_upper _ hs) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (mul_le_mul_of_nonneg_right (abs_sub_le _ ((m:ℝ)*commonDensity B g) _)
    (Nat.cast_nonneg (α:=ℝ) g.divisors.card)).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add (hc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hm' (sub_le_sub_left (min_le_left _ _) _)) hC.le))
    (mul_le_mul hx ((hd' g hg hu).trans (Real.rpow_le_rpow_of_exponent_le hm'
      (sub_le_sub_left (min_le_right _ _) _))) (by positivity) (by norm_num))

theorem long_classes (hα : α < 679/913) :
    ∃ η : ℝ, 0 < η ∧ ∃ K : ℝ, 0 < K ∧
    ∀ᶠ X : ℕ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (X:ℝ)^α →
      ∀ a : ℕ, Squarefree (a.gcd b) →
        |(below X a b:ℝ)-((X:ℝ)/b)*commonDensity (b/a.gcd b) (a.gcd b)| *
          (a.gcd b).divisors.card ≤ K*((X:ℝ)^(1-η)/b) := by
  obtain ⟨β,hβ,hβ'⟩ := exists_between (show (234:ℝ)/913 < 1-α by linarith)
  have hp : 0 < β := by linarith
  have hs : 0 < 1-α-β := by linarith
  obtain ⟨δ,hd,C,hC,h⟩ := long_adjusted hβ
  refine ⟨β*δ,mul_pos hp hd,2*C,by positivity,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop 1,(go_up hs).eventually (eventually_ge_atTop 2),
    (go_up hp).eventually (eventually_ge_atTop (M:ℝ))]
    with X hX hx hy
  intro b hpos hb a ha
  obtain ⟨r,hr,ht,he⟩ := residue_rep hpos a
  obtain ⟨hl,hu⟩ := range_lengths hr ht (by linarith) hX hb hx
  have hm : M ≤ len X r b := by exact_mod_cast hy.trans hu
  obtain ⟨h1,_,h3⟩ := compare_len hr ht hl
  have htop : (top (len X r b) r b:ℝ) ≤ X := by exact_mod_cast top_len (b:=b) (ht.trans hl)
  have hz := hM _ hm r b hr ht
    ((Real.rpow_le_rpow (by positivity) htop hp.le).trans hu) (by rwa [he.gcd_eq]) _ h1
  rw [← below_eq X hr ht (ht.trans hl),same_below X he,he.gcd_eq] at hz
  exact hz.trans ((mul_le_mul_of_nonneg_left (interval_bound hd hX hu h3)
    hC.le).trans_eq (by ring))

end

end Steps.Sieve
