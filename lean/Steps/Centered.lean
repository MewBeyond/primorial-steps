import Steps.UniversalWinner

/-! Centering separately lets the moduli have different leading rates. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

noncomputable def center (w : ℝ) (u : ℕ → ℝ) (m : ℕ) : ℝ := u m - w*m

lemma Follows.centered {w : ℝ} {u : ℕ → ℝ} {f : ℝ → ℝ} (h : Follows w u f) :
    Follows 0 (center w u) f := by
  obtain ⟨C,hC⟩ := h
  refine ⟨|w|+C,fun y hy => ?_⟩
  refine (abs_sub_le _ _ _).trans (_root_.add_le_add ?_ (hC y hy))
  have hv := (Nat.one_le_floor_iff _).mp (show 1 ≤ ⌊Real.exp y⌋₊ by omega)
  have hs : 1 ≤ Real.sqrt (Real.exp y) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hv)
  have he := Nat.floor_le (Real.exp_pos y).le
  have hx := Nat.lt_floor_add_one (Real.exp y)
  rw [residual, residual, center, zero_mul, sub_zero, ← sub_div,sub_sub_sub_cancel_left,
    ← mul_sub, abs_div,abs_of_pos (by positivity : 0 < Real.sqrt (Real.exp y)),
    abs_mul, abs_of_nonneg (sub_nonneg.mpr he)]
  exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))

lemma root_floor {v : ℝ} (hm : 2 ≤ ⌊Real.exp v⌋₊) :
    Real.sqrt (Real.exp v) ≤ 2*Real.sqrt (⌊Real.exp v⌋₊ : ℕ) := by
  have hn : (2:ℝ) ≤ (⌊Real.exp v⌋₊ : ℕ) := by exact_mod_cast hm
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith [Nat.lt_floor_add_one (Real.exp v)]

def StableAt (u : ℕ → ℝ) (f : ℝ → ℝ) (K x : ℝ) : Prop :=
  ∀ T : ℝ, 2 ≤ ⌊Real.exp (x+T)⌋₊ → |f (x+T)-f x| ≤ 1 →
    |u ⌊Real.exp (x+T)⌋₊| ≤ K*Real.sqrt (⌊Real.exp (x+T)⌋₊ : ℕ)

lemma calm_bound {u : ℕ → ℝ} {f : ℝ → ℝ} {x : ℝ} (s : Bool)
    (hu : Follows 0 u f) (hc : Calm f x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, StableAt u f K (x+sign s*t) := by
  obtain ⟨C,hC⟩ := hu
  obtain ⟨B,hB⟩ := hc s
  refine ⟨(|C|+1+|B|)*2,by positivity,?_⟩
  filter_upwards [hB] with t ht T hm he
  have h := translated s (hC _ hm) he
  rw [abs_sign] at h
  have hl := (abs_sub_le (residual 0 u (x+sign s*t+T)) (f (x+sign s*t)) 0).trans
    (_root_.add_le_add h (by simpa only [sub_zero] using ht : |f (x+sign s*t)-0| ≤ B))
  rw [sub_zero,residual,zero_mul,sub_zero,abs_div,abs_of_pos (by positivity :
    0 < Real.sqrt (Real.exp (x+sign s*t+T)))] at hl
  rw [mul_assoc]
  exact ((div_le_iff₀ (by positivity)).mp hl).trans (mul_le_mul
    (by linarith only [le_abs_self C,le_abs_self B] : C+1+B ≤ |C|+1+|B|)
    (root_floor hm) (by positivity) (by positivity))

end Steps.Slope.Race
