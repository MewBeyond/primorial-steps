import Steps.Coefficients
import Steps.Upstream

/-! Exact length-four search parameters. The external prime-support bound
    and the two finite computations have different types. -/

namespace Steps.Quartet

open Nat Finset

set_option exponentiation.threshold 100000
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def bits (d : ℕ) : ℕ :=
  if d ∈ [2,4,8,16,32] then 47 else
  if d ∈ [6,12,18,24,36] then 67 else
  if d ∈ [10,20] then 76 else
  if d ∈ [14,28] then 82 else
  if d = 22 then 90 else
  if d = 26 then 93 else
  if d = 30 then 95 else 98

def cutoff (d : ℕ) : ℕ :=
  match bits d with
  | 47 => 1024
  | 67 => 8192
  | 76 => 32768
  | 82 => 65536
  | 90 => 262144
  | 93 => 327680
  | 95 => 393216
  | _ => 524288

def factors : List ℕ := [1,4,8,9,16,32,36]

def cases : List (ℕ × ℕ) :=
  (List.range 37).flatMap fun d =>
    if 0 < d ∧ 2 ∣ d then (factors.filter (fun g => decide (g ∣ d))).map (d, ·) else []

theorem case_count : cases.length = 37 := by decide +kernel

lemma in_cases {d g : ℕ} :
    (d,g) ∈ cases ↔ 0 < d ∧ d ≤ 36 ∧ 2 ∣ d ∧ g ∈ factors ∧ g ∣ d := by
  simp only [cases, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨z, hz, hm⟩
    split at hm
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq] at hm
      obtain ⟨t, ⟨ht, hd⟩, rfl, rfl⟩ := hm
      exact ⟨by omega, by omega, by omega, ht, hd⟩
    · simp at hm
  · rintro ⟨hp, he, hd, hg, hgd⟩
    refine ⟨d, by omega, ?_⟩
    rw [if_pos ⟨hp,hd⟩]
    exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨hg,decide_eq_true hgd⟩,rfl⟩

lemma gcd_supported {g : ℕ} (hg : g ∈ factors) : g ∣ 6^5 := by
  have ht : ∀ z ∈ factors, z ∣ 6^5 := by decide +kernel
  exact ht g hg

lemma allowed {d g : ℕ} (hd : 0 < d) (he : d ≤ 36) (ht : 2 ∣ d)
    (hg : Full 2 g) (hgd : g ∣ d) : (d,g) ∈ cases := by
  have h : ∀ d ∈ range 37, ∀ g ∈ range 37,
      0 < d → 2 ∣ d → 0 < g → g ∣ d →
      (∀ p ∈ range 37, p.Prime → p ∣ g → p^2 ∣ g) → g ∈ factors := by decide +kernel
  have hu : g ≤ d := Nat.le_of_dvd hd hgd
  exact in_cases.mpr ⟨hd, he, ht, h d (mem_range.mpr (by omega)) g
    (mem_range.mpr (by omega)) hd ht hg.1 hgd (fun p _ => hg.2 p), hgd⟩

/-- Integer consequence of the external prime-support estimate at the first
    centre, divided by the common divisor. -/
def SupportGap : Prop :=
  ∀ g x v : ℕ, 0 < g → 0 < v → v < x → x.Coprime v →
    Full 2 (g*(x-v)) → Full 2 (g*x) → Full 2 (g*(x+v)) →
    x^1000 < 2^34000 * max (v^1000) (rad (g*v)^12409)

def support (d : ℕ) : ℕ :=
  match bits d with
  | 47 => 2
  | 67 => 6
  | 76 => 10
  | 82 => 14
  | _ => d

lemma support_bound {d : ℕ} (hd : 0 < d) (he : d ≤ 36) (ht : 2 ∣ d) :
    rad d ≤ support d := by
  have ht' : ∀ a ∈ range 37, 0 < a → 2 ∣ a →
      0 < support a ∧ ∀ p ∈ range 37, p.Prime → p ∣ a → p ∣ support a := by decide +kernel
  obtain ⟨hv, hw⟩ := ht' d (mem_range.mpr (by omega)) hd ht
  apply Nat.le_of_dvd hv
  have hb : rad d ^ 1 ∣ support d := by
    apply power_product (fun _ hp => prime_of_mem_primeFactors hp)
    intro p hp
    have hu := dvd_of_mem_primeFactors hp
    rw [pow_one]
    exact hw p (mem_range.mpr ((Nat.le_of_dvd hd hu).trans_lt (by omega)))
      (prime_of_mem_primeFactors hp) hu
  rwa [pow_one] at hb

theorem size_table {d : ℕ} (hd : 0 < d) (he : d ≤ 36) (ht : 2 ∣ d) :
    2^34000 * max (d^1000) (rad d^12409) < (2^bits d)^1000 := by
  have h : ∀ a ∈ range 37, 0 < a → 2 ∣ a →
      2^34000 * max (a^1000) (support a^12409) < (2^bits a)^1000 := by decide +kernel
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (max_le_max le_rfl
    (Nat.pow_le_pow_left (support_bound hd he ht) _))) (h d (mem_range.mpr (by omega)) hd ht)

/-- The weakened real exponent is an upper rounding of the published exponent.
    The centre and difference here are the actual integers before reduction. -/
def SupportReal : Prop :=
  ∀ y d : ℕ, 0 < d → d < y → Full 2 (y-d) → Full 2 y → Full 2 (y+d) →
    (y : ℝ) < 2^34 * (y.gcd d : ℝ) *
      max ((d / y.gcd d : ℕ) : ℝ) ((rad d : ℝ) ^ ((12409 : ℝ) / 1000))

theorem support_of_real (h : SupportReal) : SupportGap := by
  intro g x v hg hv hx hc h₁ h₂ h₃
  have hh := h (g*x) (g*v) (Nat.mul_pos hg hv) (Nat.mul_lt_mul_of_pos_left hx hg)
    (by rwa [← Nat.mul_sub]) h₂ (by rwa [← Nat.left_distrib])
  have he : (g*x).gcd (g*v) = g := by rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
  rw [he, Nat.mul_div_cancel_left _ hg, Nat.cast_mul, mul_comm (2^34 : ℝ), mul_assoc] at hh
  have hg' : (0 : ℝ) < g := by positivity
  have ht := pow_lt_pow_left₀ ((mul_lt_mul_iff_right₀ hg').mp hh)
    (Nat.cast_nonneg _) (by decide : 1000 ≠ 0)
  have hj : ((12409 : ℝ) / 1000) * (↑(1000 : ℕ) : ℝ) = ↑(12409 : ℕ) := by norm_num
  have hk : 34 * 1000 = (34000 : ℕ) := by decide
  rw [mul_pow, ← pow_mul, hk] at ht
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_max, Nat.cast_pow,
    Nat.cast_pow]
  rcases le_total (v : ℝ) ((rad (g*v) : ℝ)^((12409 : ℝ)/1000)) with hu | hu
  · rw [max_eq_right hu, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), hj, Real.rpow_natCast] at ht
    exact ht.trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  · rw [max_eq_left hu] at ht
    exact ht.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))

theorem center_limit (h : SupportGap) {g x v : ℕ} (hg : 0 < g) (hv : 0 < v)
    (hx : v < x) (hc : x.Coprime v) (hd : g*v ≤ 36) (ht : 2 ∣ g*v)
    (h₁ : Full 2 (g*(x-v))) (h₂ : Full 2 (g*x)) (h₃ : Full 2 (g*(x+v))) :
    x < 2 ^ bits (g*v) := by
  have hu := h g x v hg hv hx hc h₁ h₂ h₃
  have hw := size_table (Nat.mul_pos hg hv) hd ht
  have hle := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left v hg) 1000
  exact lt_of_not_ge fun hh => (hu.trans ((lt_of_le_of_lt (Nat.mul_le_mul_left _
    (max_le_max hle le_rfl)) hw))).not_ge (Nat.pow_le_pow_left hh _)

end Steps.Quartet
