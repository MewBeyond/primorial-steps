import Steps.TwoGains

/-! Excluding all large composites except prime squares. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


def PrimeSquare (b : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p^2 = b

lemma factor_cases {b : ℕ} (hb : 2 ≤ b) (hn : ¬b.Prime) (hs : ¬PrimeSquare b) :
    b.minFac^3 ≤ b ∨ ∃ q : ℕ, q.Prime ∧ b.minFac ≠ q ∧ b.minFac*q = b := by
  let p := b.minFac
  obtain ⟨hp,_⟩ := least_factor hb hn
  have h₂ : 2 ≤ p := hp.two_le
  obtain ⟨q,hq⟩ : p ∣ b := Nat.minFac_dvd b
  have hu : 0 < q := Nat.pos_of_mul_pos_left (show 0 < p*q by omega)
  have hq' : q ≠ 1 := by
    intro he
    have he' : b = p := by rw [hq,he,mul_one]
    exact hn (he'.symm ▸ (hp : p.Prime))
  by_cases hprime : q.Prime
  · refine .inr ⟨q,hprime,?_,hq.symm⟩
    intro he
    exact hs ⟨p,hp,by rw [sq];exact (congrArg (p*·) he).trans hq.symm⟩
  have hd : q.minFac ∣ b := dvd_trans (Nat.minFac_dvd q)
    (hq.symm ▸ (dvd_mul_left q p) : q ∣ b)
  have hle : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hq').two_le hd
  have hsq : p^2 ≤ q :=
    (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hu hprime)
  exact .inl (show p^3 ≤ b by rw [pow_succ',hq];exact Nat.mul_le_mul_left p hsq)

lemma large_gain {b : ℕ} (hb : 2^32 ≤ b) (hn : ¬b.Prime) (hs : ¬PrimeSquare b) :
    Real.log b - 2 ≤ Real.sqrt b * (rate b - harm b) := by
  have hb' : 0 < b := by omega
  have hp : b.minFac.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_dvd b
  have ht := mul_le_mul_of_nonneg_left
    (le_sub_iff_add_le'.mpr (factor_bound hb' hp hd)) (Real.sqrt_nonneg b)
  by_cases h : b.minFac ≤ 32
  · exact (light_factor hb hp.two_le h).trans ht
  have hu : 32 ≤ b.minFac := by omega
  rcases factor_cases (by omega : 2 ≤ b) hn hs with hh | ⟨q,hq,hne,he⟩
  · exact (cube_factor hu hb' hh).trans ht
  have hdq : q ∣ b := by rw [← he];exact dvd_mul_left _ _
  have hl := two_factors hb' hp hd hq hdq hne
  have hr := paired_factor hu hq.two_le hb' he (Nat.minFac_sq_le_self hb' hn)
  rw [← mul_add] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (by linarith only [hl]) (Real.sqrt_nonneg b))

theorem beat_root_log {b q : ℕ} (hb : 2^32 ≤ b) (hn : ¬b.Prime) (hs : ¬PrimeSquare b)
    (hq : q.Prime) (h : b ≤ q)
    (hg : (q:ℝ)-b ≤ 22/25 * Real.sqrt b * Real.log b) :
    rate q < rate b := by
  have hb' : (2:ℝ)^32 ≤ b := by exact_mod_cast hb
  have hh : (0:ℝ) < b := by linarith only [hb']
  have hz : (65536:ℝ) ≤ Real.sqrt b :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hb'])
  have hl := Real.log_le_log (by positivity) hb'
  rw [Real.log_pow] at hl
  push_cast at hl
  have ht := tax (D := 100) (by omega : 2 ≤ b) (by norm_num) (by linarith)
  have he := comparison_scale (by omega : 2 ≤ b) hq h
  have hu : ((q:ℝ)-b) / Real.sqrt b ≤ 22/25 * Real.log b := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hg]
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg (b:ℝ))
  linarith only [he,hu,ht,hl,Real.log_two_gt_d9,large_gain hb hn hs]

end Steps.Slope
