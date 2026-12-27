import Steps.ReturnPower
import Steps.ReturnLaw

/-! Near returns with substantially more errors than one prime can detect. -/

namespace Steps.Returns

open Finset Filter Steps.Sieve
open scoped Classical BigOperators

noncomputable section

variable {m n p q s t X Y U V H D i j r : ℕ} {c δ : ℝ}

open Real
variable {a b : ℕ}

lemma cover_size {d : ℝ} (hc : 0 < c) (hd : c < d) (hd' : d ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∃ Y : ℕ, 512 ≤ Y ∧ Y ≤ X ∧ (Y:ℝ) ≤ (X:ℝ)^d ∧
      exp ((X:ℝ)^c) ≤ ((4^(6*Y):ℕ):ℝ) := by
  filter_upwards [eventually_ge_atTop 1,(go_up hc).eventually (eventually_ge_atTop 512),
    (go_up (sub_pos.mpr hd)).eventually (eventually_ge_atTop 2)] with X hx hh hi
  let Y := ⌈(X:ℝ)^c⌉₊
  have hp : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hl : (X:ℝ)^c ≤ Y := Nat.le_ceil _
  have he : (Y:ℝ) ≤ (X:ℝ)^d := by
    calc
      _ ≤ (X:ℝ)^c+1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 2*(X:ℝ)^c := by linarith
      _ ≤ (X:ℝ)^(d-c)*(X:ℝ)^c := mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := by rw [← rpow_add (by linarith : (0:ℝ)<X),sub_add_cancel]
  have ht := he.trans (rpow_le_rpow_of_exponent_le hp hd')
  rw [rpow_one] at ht
  refine ⟨Y,by exact_mod_cast hh.trans hl,by exact_mod_cast ht,he,?_⟩
  rw [← le_log_iff_exp_le (by positivity),Nat.cast_pow,log_pow]
  push_cast
  linarith only [hl,Nat.cast_nonneg (α:=ℝ) Y,
    mul_le_mul_of_nonneg_left log_four (Nat.cast_nonneg Y)]

theorem robust (hc : 0 < c) (hd : c < 679/1826)
    (h₁ : δ+c < 1) (h₂ : δ+4*c < 2) :
    ∀ᶠ X : ℕ in atTop, ∀ s t : ℕ, 0 < s → 0 < t →
      (failures X (affine s t):ℝ) ≤ (X:ℝ)^δ →
        exp ((X:ℝ)^c) < ((t*s^2:ℕ):ℝ) := by
  obtain ⟨d,hcd,h⟩ := exists_between
    (lt_min hd (lt_min (show c < 1-δ by linarith) (show c < (2-δ)/4 by linarith)))
  obtain ⟨hd,h⟩ := lt_min_iff.mp h
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h
  filter_upwards [lower_uniform hd,cover_size hc hcd (by linarith),
    beat_one (show δ+d < 1 by linarith),beat_two (show δ < 1 by linarith)
      (show δ+4*d < 2 by linarith)] with X hl hh hx hy
  intro s t hs ht he
  obtain ⟨Y,hY,hu,hv,hw⟩ := hh
  by_contra! hn
  rcases hl Y hY hv s t (by positivity) (by exact_mod_cast hn.trans hw) with h|h
  · exact (hx _ _ hY hu hv he).not_ge h
  exact (hy _ _ hv he).not_ge h

theorem near_return (hc : 0 < c) (hd : c < 679/1826)
    (h₁ : δ+c < 1) (h₂ : δ+4*c < 2) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℕ, 0 < t → (changes X t:ℝ) ≤ (X:ℝ)^δ →
      exp ((X:ℝ)^c) < (t:ℝ) := by
  filter_upwards [robust hc hd h₁ h₂] with X hh
  intro t ht he
  simpa only [one_pow,mul_one] using hh 1 t (by decide) ht
    (le_trans (by exact_mod_cast changes_dominate X t) he)


end

end Steps.Returns
