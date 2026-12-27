import Steps.MeshClass

/-! Prime powers and the fractional part of the length contribute only a square-root error. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


open Steps.Slope Steps.Contour

def classPrime (b r j m : ℕ) :=
  phi b * mass (primes b r 1 (dilate b j m)) - (b:ℝ)/j*m

def smallGap (b r j m : ℕ) := classPrime b r j m - apError b r (dilate b j m)

variable {b r j : ℕ} {τ : Line}

lemma gap_small (hj : j ∈ units b) (r : ℕ) {m : ℕ} (hm : 8 ≤ m) :
    |smallGap b r j m| ≤ phi b*(2*Real.log 4)*Real.sqrt (b:ℝ)*Real.sqrt (m:ℝ) + 1 := by
  obtain ⟨hp,hb,_⟩ := mem_units.mp hj
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hf := phi_pos (hp.trans_le hb)
  have h1 := power_gap b r (hm.trans (dilate_ge hp hb m))
  have h2 := Real.sqrt_le_sqrt (show (dilate b j m:ℝ) ≤ (b:ℝ)*m by
    exact_mod_cast dilate_le b j m)
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at h2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 := mul_le_mul_of_nonneg_left h3 hf.le
  rw [← abs_of_pos hf,← abs_mul,abs_of_pos hf] at h4
  obtain ⟨hl,hu⟩ := dilate_fraction b hp m
  rw [smallGap,classPrime,apError,abs_le]
  constructor <;> linarith only [hl,hu,(abs_le.mp h4).1,(abs_le.mp h4).2]

lemma sqrt_transport (τ : Line) {s : ℕ → ℕ}
    (hs : ∀ᶠ m : ℕ in atTop, (s m:ℝ) ≤ 2*m) :
    Beyond τ (fun m => Real.sqrt (s m : ℝ)) := by
  have hf : Beyond τ (fun n => Real.sqrt (n:ℝ)) := fun σ hσ =>
    moment_sqrt σ (τ.property.1.trans_lt hσ)
  apply (hf.scale (Real.sqrt 2)).major
  filter_upwards [hs] with n hn
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt hn

lemma small_moment (hj : j ∈ units b) (r : ℕ) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hu : ∀ᶠ m : ℕ in atTop, (s m:ℝ) ≤ 2*m) :
    Beyond τ (fun m => smallGap b r j (s m)) := by
  refine (((sqrt_transport τ hu).scale (phi b*(2*Real.log 4)*Real.sqrt (b:ℝ))).add
    (beyond_const τ 1)).major ?_
  filter_upwards [hs.eventually (eventually_ge_atTop (8:ℕ))] with n hn
  rw [Real.norm_eq_abs]
  exact gap_small hj r hn


end

end Steps.Sampling
