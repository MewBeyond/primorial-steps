import Steps.MediumRates

/-! One small factor or two distinct factors. The critical ratio is sqrt(b)/p. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


lemma log_start {p : ℕ} (hp : 32 ≤ p) : 2 ≤ Real.log p - 1 := by
  have h : (2:ℝ)^5 ≤ p := by exact_mod_cast (show 2^5 ≤ p by omega)
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hh
  push_cast at hh
  linarith only [hh,Real.log_two_gt_d9]

lemma log_avg {p : ℕ} (hp : 2 ≤ p) : Real.log p - 1 ≤ (p:ℝ) * avg p := by
  have hh := (harm_logs (n := p) (by omega)).2.2
  have hz := Real.log_le_log (by positivity) (show (p:ℝ) ≤ p+1 by linarith)
  have hv : 0 ≤ avg p := le_trans (by positivity) (avg_bounds hp).1
  linarith only [hh,hz,hv,avg_times hp]

lemma light_factor {b p : ℕ} (hb : 2^32 ≤ b) (hp : 2 ≤ p) (h : p ≤ 32) :
    Real.log b - 2 ≤ Real.sqrt b * avg p := by
  have hb' : (2:ℝ)^32 ≤ b := by exact_mod_cast hb
  have hz : (65536:ℝ) ≤ Real.sqrt b :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have he := Real.sq_sqrt (Real.sqrt_nonneg (b:ℝ))
  have hl : (256:ℝ) ≤ Real.sqrt (Real.sqrt b) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hu := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (Real.sqrt b) by positivity)
  rw [Real.log_sqrt (by positivity),Real.log_sqrt (by positivity)] at hu
  have hq := (one_div_le_one_div_of_le (show (0:ℝ) < p by positivity)
     (show (p:ℝ) ≤ 32 by exact_mod_cast h)).trans (avg_bounds hp).1
  have hk := mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg b)
  have ht := mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg (Real.sqrt b))
  linarith only [hu,hk,ht,he,hl]

lemma log_ratio {p b : ℕ} (hp : 2 ≤ p) (hb : 0 < b) :
    Real.log (Real.sqrt b / p) = Real.log b / 2 - Real.log p := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt (by positivity)]

lemma scaled_avg {p : ℕ} (hp : 2 ≤ p) (z : ℝ) (hz : 0 ≤ z) :
    z / p * (Real.log p - 1) ≤ z * avg p := by
  have hh := mul_le_mul_of_nonneg_left (log_avg hp) (show 0 ≤ z/p by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)] at hh
  exact hh

lemma cube_factor {b p : ℕ} (hp : 32 ≤ p) (hb : 0 < b) (hc : p^3 ≤ b) :
    Real.log b - 2 ≤ Real.sqrt b * avg p := by
  have h₁ : 2 ≤ p := by omega
  let t := Real.sqrt b / p
  have hh : 4 ≤ t := by
    unfold t
    rw [le_div_iff₀ (by positivity),Real.le_sqrt (by positivity) (by positivity)]
    have hs : (p:ℝ)^3 ≤ b := by exact_mod_cast hc
    have ht := mul_le_mul_of_nonneg_right (show (32:ℝ) ≤ p by exact_mod_cast hp)
      (sq_nonneg (p:ℝ))
    linarith only [hs,ht,sq_nonneg (p:ℝ)]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < t/2 by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at hlog
  have hprod := mul_le_mul_of_nonneg_left (log_start hp) (by linarith : 0 ≤ t-2)
  have he : Real.log t = Real.log b / 2 - Real.log p := log_ratio h₁ hb
  refine le_trans ?_ (scaled_avg h₁ _ (Real.sqrt_nonneg b))
  change Real.log b - 2 ≤ t * _
  linarith only [hprod,hh,he,hlog,Real.log_two_lt_d9]

lemma paired_factor {p q b : ℕ} (hp : 32 ≤ p) (hq : 2 ≤ q)
    (hb : 0 < b) (hf : p*q = b) (hs : p^2 ≤ b) :
    Real.log b - 2 ≤ Real.sqrt b * avg p + Real.sqrt b * avg q := by
  let z := Real.sqrt b
  let t := z / p
  have h₁ : 2 ≤ p := by omega
  have he : (p:ℝ)*q = b := by exact_mod_cast hf
  have hh : 1 ≤ t := by
    change 1 ≤ Real.sqrt b / p
    rw [le_div_iff₀ (by positivity),one_mul,Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hs
  have ht : 0 < t := by linarith
  have htz : t*z = q := by
    unfold t z
    rw [div_mul_eq_mul_div,← sq,Real.sq_sqrt (by positivity),div_eq_iff (by positivity)]
    exact he.symm.trans (mul_comm _ _)
  have hp' : t*(Real.log p - 1) ≤ z * avg p := scaled_avg h₁ _ (Real.sqrt_nonneg b)
  have hq' : Real.log q - 1 ≤ t * (z * avg q) := by
    rw [← mul_assoc,htz]
    exact log_avg hq
  have hlog : Real.log b = Real.log p + Real.log q := by
    rw [← he,Real.log_mul (by positivity) (by positivity)]
  have htlog : Real.log t = Real.log b / 2 - Real.log p := log_ratio h₁ hb
  have haux : 0 ≤ (t-1)*(Real.log p-1)-2*Real.log t := by
    linarith only [Real.log_le_sub_one_of_pos ht,
      mul_le_mul_of_nonneg_left (log_start hp) (sub_nonneg.mpr hh)]
  have hpos := mul_nonneg (sub_nonneg.mpr hh) haux
  have id : t*(Real.log b-2) + (t-1)*((t-1)*(Real.log p-1)-2*Real.log t) =
      t*(t*(Real.log p-1))+(Real.log q-1) := by
    rw [htlog,hlog]
    ring
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add]
  linarith only [id,hpos,mul_le_mul_of_nonneg_left hp' ht.le,hq']

end Steps.Slope
