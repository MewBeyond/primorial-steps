import Steps.DivisorRates

/-! Strict comparisons within each of two families. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


lemma avg_times {n : ℕ} (h : 2 ≤ n) :
    avg n * ((n:ℝ)-1) = harm n - 1 :=
  div_mul_cancel₀ _ (sub_pos.mpr (two_cast h)).ne'

lemma baseline {p q : ℕ} (hp : 2 ≤ p) (h : p < q) :
    harm p + avg p < harm q + avg q := by
  have hq : 2 ≤ q := by omega
  have ht := (harm_interval h.le).1
  have hu : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hv : (p:ℝ) < q := by exact_mod_cast h
  rw [div_le_iff₀ hu] at ht
  have hr := mul_le_mul_of_nonneg_left (avg_bounds hp).2 (sub_nonneg.mpr hv.le)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (two_cast hq)).le
  linarith only [ht,hr,hv,avg_times hp,avg_times hq]

lemma prime_beats_later {p b : ℕ} (hp : p.Prime) (h : p < b) :
    rate p < rate b := by
  have hn : 0 < b := hp.pos.trans h
  have ht : b.minFac.Prime := Nat.minFac_prime (by have := hp.two_le;omega)
  rw [prime_formula hp]
  exact (baseline hp.two_le h).trans_le
    ((add_le_add_left (avg_anti ht.two_le (Nat.minFac_le hn)) _).trans
      (factor_bound hn ht (Nat.minFac_dvd _)))

theorem prime_increasing {p q : ℕ} (hp : p.Prime) (_hq : q.Prime) (h : p < q) :
    rate p < rate q := prime_beats_later hp h

noncomputable def curvature (p : ℕ) : ℝ := (harm (p^2) - harm p)/((p:ℝ)-1)

lemma curvature_bound {p : ℕ} (hp : 2 ≤ p) : curvature p < 1 := by
  have hu := (harm_interval (show p ≤ p^2 by nlinarith)).2
  rw [Nat.cast_pow] at hu
  rw [curvature,div_lt_iff₀ (sub_pos.mpr (two_cast hp))]
  apply lt_of_le_of_lt hu
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < p+1)]
  linarith only [two_cast hp]

lemma square_step {p : ℕ} (hp : 2 ≤ p) :
    harm (p^2) + curvature p < harm ((p+1)^2) + curvature (p+1) := by
  have hu := (harm_interval (show p^2 ≤ (p+1)^2 by nlinarith)).1
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_succ] at hu
  have hc : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hd : 1/(p:ℝ) < harm ((p+1)^2) - harm (p^2) := by
    apply lt_of_lt_of_le _ hu
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hc, sq_nonneg ((p:ℝ)-2)]
  have hi := one_div_le_one_div_of_le (show (0:ℝ) < p by positivity)
    (show (p:ℝ) ≤ p+1 by linarith)
  have he : curvature p * ((p:ℝ)-1) = harm (p^2)-harm p :=
    div_mul_cancel₀ _ (sub_pos.mpr (two_cast hp)).ne'
  have hf : curvature (p+1) * (p:ℝ) = harm ((p+1)^2) - harm (p+1) := by
    rw [curvature,Nat.cast_succ,add_sub_cancel_right,div_mul_cancel₀ _ (by positivity)]
  have ha : curvature p - curvature (p+1) < 1/(p:ℝ) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [harm_step] at hf
    linarith only [he,hf,hd,hi,curvature_bound hp]
  linarith only [ha,hd]

lemma square_growth {p q : ℕ} (hp : 2 ≤ p) (h : p < q) :
    harm (p^2) + curvature p < harm (q^2) + curvature q := by
  have hh : p+1 ≤ q := h
  clear h
  induction q, hh using Nat.le_induction with
  | base => exact square_step hp
  | succ q hq ih => exact ih.trans (square_step (by omega))

theorem square_increasing {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    rate (p^2) < rate (q^2) := by
  rw [square_formula hp,square_formula hq]
  exact square_growth hp.two_le h

lemma prime_upper {b q : ℕ} (hb : 2 ≤ b) (hq : q.Prime) (h : b ≤ q) :
    rate q ≤ harm b + ((q:ℝ)-b)/b + Real.log b / ((b:ℝ)-1) := by
  rw [prime_formula hq]
  apply _root_.add_le_add
  · have hc : (b:ℝ) ≤ q := by exact_mod_cast h
    have hu := (harm_interval h).2.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hc)
      (by positivity) (by linarith : (b:ℝ) ≤ b+1))
    linarith only [hu]
  exact (avg_anti hb h).trans (div_le_div_of_nonneg_right
    (harm_logs (by omega : 1 ≤ b)).2.1 (sub_pos.mpr (two_cast hb)).le)

end Steps.Slope
