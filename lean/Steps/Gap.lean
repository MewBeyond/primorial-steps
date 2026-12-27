import Steps.Upstream

/-! A separate search bound from the gap between members of a powerful triple. -/

namespace Steps

open Nat

/-- The real-power gap estimate for triples, kept separate from both abc inputs. -/
def TripleGap : Prop :=
  ∀ n d : ℕ, 0 < d → d < n → Full 2 (n - d) → Full 2 n → Full 2 (n + d) →
    (n : ℝ) ^ (1 - 3 / Real.sqrt 10) / 52 < d

lemma beta_lower : (1 : ℝ) ≤ (1 - 3 / Real.sqrt 10) * ((20 : ℕ) : ℝ) := by
  have h : (60 : ℝ) / 19 < Real.sqrt 10 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ht : 3 / Real.sqrt 10 ≤ (19 : ℝ) / 20 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 10)).mpr
    linarith
  norm_num
  linarith

theorem integral_gap (hg : TripleGap) {n d : ℕ} (hd : 0 < d) (hn : d < n)
    (hl : Full 2 (n - d)) (hc : Full 2 n) (hr : Full 2 (n + d)) : n < (52 * d) ^ 20 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 52)).mp (hg n d hd hn hl hc hr)
  have hh := pow_lt_pow_left₀ h (by positivity) (by decide : 20 ≠ 0)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm (d : ℝ)] at hh
  have ht := (Real.rpow_le_rpow_of_exponent_le hn' beta_lower).trans_lt hh
  rw [Real.rpow_one] at ht
  exact_mod_cast ht

theorem last_center_bound (hg : TripleGap) {m N d : ℕ} (hm : 3 ≤ m)
    (hn : 0 < N) (hd : 0 < d) (hf : Progression 2 m N d) :
    N + (m - 2) * d < (52 * d) ^ 20 := by
  have he : (m - 2) * d = (m - 3) * d + d := by
    rw [← Nat.succ_mul, show (m - 3).succ = m - 2 by omega]
  refine integral_gap hg hd (by omega) ?_ (hf _ (by omega)) ?_
  · rw [show N + (m - 2) * d - d = N + (m - 3) * d by omega]
    exact hf _ (by omega)
  · rw [add_assoc, ← Nat.succ_mul]
    exact hf _ (by omega)

/-- A finite set of direct exclusions. Both the lengths and the actual starts are bounded. -/
def GapTest (L : ℕ) : Prop :=
  ∀ m d N : ℕ, 4 ≤ m → m < L → 0 < d → d < primorial m ^ 2 → 0 < N →
    N + (m - 2) * d < (52 * d) ^ 20 → ¬ReducedCap m N d → ¬Progression 2 m N d

theorem gap_test_iff {L : ℕ} (hg : TripleGap) (hl : ∀ m ≥ L, Long m) :
    (∀ m ≥ 4, IsLeast {d : ℕ | Fits 2 m d} (primorial m ^ 2)) ↔ GapTest L := by
  constructor
  · intro h m d N hm _ hd hlt hn _ _ hf
    exact hlt.not_ge ((h m hm).2 (show Fits 2 m d from ⟨hd, N, hn, hf⟩))
  intro h m hm
  rcases le_or_gt L m with he | he
  · exact squarefull_minimum (hl _ he)
  refine ⟨(canonical le_rfl hm (full_power (primorial_pos _)) (dvd_refl _)).fits, ?_⟩
  rintro d ⟨hd, N, hn, hf⟩
  by_contra! hlt
  have hw : ¬ReducedCap m N d := fun ht =>
    hlt.not_ge ((low_minimum le_rfl hm).2
      (show LowFits 2 m d from ⟨hd, N, hn, hf, ht⟩))
  exact h m d N hm he hd hlt hn (last_center_bound hg (by omega) hn hd hf) hw hf

end Steps
