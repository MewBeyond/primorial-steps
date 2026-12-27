import Steps.SieveAdmissible

/-! Many witnesses for every forbidden nonzero class modulo a prime square. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}
variable {p r s t U : ℕ} {c : ℝ}

lemma gcd_price (hp : p.Prime) (h : ¬p^2 ∣ r) :
    Squarefree (r.gcd (p^2)) ∧ (r.gcd (p^2)).divisors.card ≤ 2 := by
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right r (p^2))
  rw [he]
  rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl|rfl|rfl
  · simp
  · rw [pow_one,Nat.Prime.divisors hp]
    exact ⟨hp.prime.squarefree,by simp [hp.one_lt.ne]⟩
  exact False.elim (h (he ▸ Nat.gcd_dvd_left r (p^2)))

lemma power_square (X : ℕ) (h : (p:ℝ) ≤ (X:ℝ)^c) : ((p^2:ℕ):ℝ) ≤ (X:ℝ)^(c*2) := by
  rw [Real.rpow_mul (by positivity),Real.rpow_two,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) h _

lemma prime_common (hp : p.Prime) (h : ¬p^2 ∣ r) :
    commonDensity (p^2/r.gcd (p^2)) (r.gcd (p^2)) = density (p^2) := by
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right r (p^2))
  rw [he]
  rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl|rfl|rfl
  · simp [commonDensity,(factor_mul (p^2)).map_one]
  · rw [pow_one,show p^2/p = p by rw [pow_two,Nat.mul_div_cancel _ hp.pos]]
    rw [commonDensity,factor_prime p hp,if_neg (by simp [hp.ne_one]),mul_one,← pow_two]
  exact False.elim (h (he ▸ Nat.gcd_dvd_left r (p^2)))

theorem square_class (hc : c < 679/1826) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ (X:ℝ)^c →
      ∀ r : ℕ, ¬p^2 ∣ r →
        |(p:ℝ)^2*below X r (p^2)-X*density (p^2)| ≤ ε*X := by
  filter_upwards [relative (show c*2 < 679/913 by linarith) hε] with X hh
  intro p hp hl r hr
  have hs := (gcd_price hp hr).1
  have hz := hh _ (Nat.pow_pos hp.pos) (power_square X hl) r hs
  rw [prime_common hp hr,Nat.cast_pow] at hz
  have ht : 1 ≤ ((r.gcd (p^2)).divisors.card:ℝ) := by
    exact_mod_cast (show 1 ≤ (r.gcd (p^2)).divisors.card from
      card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hs.ne_zero⟩)
  have he := (le_mul_of_one_le_right (abs_nonneg _) ht).trans hz
  have hn : (p:ℝ)^2 ≠ 0 := by have := hp.pos;positivity
  have hv := mul_le_mul_of_nonneg_left he (sq_nonneg (p:ℝ))
  rw [show ∀ v : ℝ, (p:ℝ)^2*|v| = |(p:ℝ)^2*v| from
    fun v => by rw [abs_mul,abs_of_nonneg (sq_nonneg (p:ℝ))], mul_sub,← mul_assoc,
    mul_div_cancel₀ _ hn,mul_left_comm _ ε,mul_div_cancel₀ _ hn] at hv
  exact hv

theorem sharp_witnesses (hc : c < 679/1826) {θ : ℝ} (hθ : θ < 6/Real.pi^2) :
    ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ (X:ℝ)^c →
      ∀ r : ℕ, ¬p^2 ∣ r → θ*X ≤ (p:ℝ)^2 * below X r (p^2) := by
  filter_upwards [square_class hc (sub_pos.mpr hθ)] with X hh
  intro p hp hl r hr
  have h := (neg_le_abs _).trans (hh p hp hl r hr)
  have h' := mul_le_mul_of_nonneg_left (density_lower (p^2)) (Nat.cast_nonneg (α:=ℝ) X)
  linarith only [h,h']

theorem witnesses (hc : c < 679/1826) :
    ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ (X:ℝ)^c →
      ∀ r : ℕ, ¬p^2 ∣ r → X ≤ 2*p^2 * below X r (p^2) := by
  filter_upwards [sharp_witnesses hc half_basel] with X hh
  intro p hp hl r hr
  have h : (X:ℝ) ≤ 2*(p:ℝ)^2 * below X r (p^2) := by linarith only [hh p hp hl r hr]
  exact_mod_cast h

def failures (X : ℕ) (f : ℕ → ℕ) :=
  ((Icc 1 X).filter (fun n => Squarefree n ∧ ¬Squarefree (f n))).card

def Respects (f : ℕ → ℕ) (q : ℕ) :=
  ∀ x y : ℕ, x ≡ y [MOD q] → f x ≡ f y [MOD q]

lemma witness_count {f : ℕ → ℕ} (hp : p.Prime) (he : Respects f (p^2))
    (hr : p^2 ∣ f r) : below X r (p^2) ≤ failures X f := by
  apply card_le_card
  intro n hn
  obtain ⟨hn,hy,hf⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn,hf,fun h => ?_⟩
  apply Nat.squarefree_iff_prime_squarefree.mp h p hp
  rw [← pow_two]
  exact Nat.dvd_of_mod_eq_zero ((he n r hy).trans (Nat.modEq_zero_iff_dvd.mpr hr))

theorem local_obstruction (hc : c < 679/1826) :
    ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ (X:ℝ)^c →
      ∀ f : ℕ → ℕ, Respects f (p^2) → 2*p^2*failures X f < X →
        ∀ r : ℕ, p^2 ∣ f r → p^2 ∣ r := by
  filter_upwards [witnesses hc] with X hh
  intro p hp hl f he ht r hr
  by_contra! h
  exact ht.not_ge ((hh p hp hl r h).trans (Nat.mul_le_mul_left _ (witness_count hp he hr)))


end

end Steps.Sieve
