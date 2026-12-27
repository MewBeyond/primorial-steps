import Steps.HeightFilter

/-! Relate comparisons between integer powers to the usual real liminf. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical
open Filter

lemma natural_between {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ p q : ℕ, 0 < q ∧ x < (p:ℝ)/q ∧ (p:ℝ)/q < y := by
  have hp : 0 < y-x := sub_pos.mpr h
  obtain ⟨q,hq⟩ := exists_nat_gt (1/(y-x))
  have h₁ : 0 < (q:ℝ) := (by positivity : 0 < 1/(y-x)).trans hq
  have h₂ := (div_lt_iff₀ hp).mp hq
  refine ⟨⌊x*q⌋₊+1,q,by exact_mod_cast h₁,(lt_div_iff₀ h₁).mpr ?_,(div_lt_iff₀ h₁).mpr ?_⟩
  · push_cast
    exact Nat.lt_floor_add_one _
  push_cast
  linarith only [Nat.floor_le (mul_nonneg hx h₁.le),h₂]

lemma log_compare {p q x y : ℕ} (hx : 2 ≤ x) (hy : 0 < y) (hq : 0 < q) :
    ((p:ℝ)/q < Real.log y/Real.log x ↔ x^p < y^q) ∧
    (Real.log y/Real.log x < (p:ℝ)/q ↔ y^q < x^p) := by
  have hx' : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp := Real.log_pos hx'
  have hlo : (0:ℝ) < x := by linarith
  have hh := Real.log_lt_log_iff (pow_pos hlo p) (pow_pos hy' q)
  have hi := Real.log_lt_log_iff (pow_pos hy' q) (pow_pos hlo p)
  rw [Real.log_pow,Real.log_pow] at hh hi
  rw [div_lt_div_iff₀ hq' hp,div_lt_div_iff₀ hp hq',mul_comm (Real.log y)]
  exact ⟨by exact_mod_cast hh,by exact_mod_cast hi⟩

lemma compare_rat {u v p q : ℕ} (hv : 0 < v) (hq : 0 < q) :
    (p:ℝ)/q < (u:ℝ)/v ↔ p*v < u*q := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hq) (by exact_mod_cast hv)]
  norm_cast

theorem Below.real {m k u v : ℕ} {f : ℕ → ℕ → ℕ} (h : Below m k f u v)
    (hm : 2 ≤ m) (hf : Statistic m f) (hv : 0 < v) :
    (u:ℝ)/v ≤ index m k f := by
  apply (le_liminf_iff (upper_stat hm hf) lower_stat).mpr
  intro y hy
  rcases lt_or_ge y 0 with h₀|h₀
  · exact Eventually.of_forall (fun _ => h₀.trans_le (div_nonneg (Real.log_natCast_nonneg _)
      (Real.log_natCast_nonneg _)))
  obtain ⟨p,q,hq,hl,hu⟩ := natural_between h₀ hy
  have hw := (compare_rat hv hq).mp hu
  obtain ⟨L,hL⟩ := h p q (by rwa [mul_comm q]) 1 (by decide)
  apply eventually_height.mpr
  refine ⟨L+2,fun N d hx hn hd hr => hl.trans ?_⟩
  have h' := hL N d hn hd (by omega) hr
  rw [one_mul] at h'
  exact (log_compare (x := top m N d) (by omega) (hf N d hn hd).1 hq).1.mpr h'

theorem Approaches.real {m k u v : ℕ} {f : ℕ → ℕ → ℕ} (h : Approaches m k f u v)
    (hm : 2 ≤ m) (hf : Statistic m f) (hv : 0 < v) :
    index m k f ≤ (u:ℝ)/v := by
  apply (liminf_le_iff (upper_stat hm hf) lower_stat).mpr
  intro y hy
  obtain ⟨p,q,hq,hl,hu⟩ := natural_between (by positivity) hy
  have hw := (compare_rat hq hv).mp hl
  apply frequent_height.mpr
  intro L
  obtain ⟨N,d,hn,hd,hx,hr,h'⟩ := h p q (by rwa [mul_comm v]) (L+2) (by omega)
  refine ⟨N,d,by omega,hn,hd,hr,lt_trans ?_ hu⟩
  exact (log_compare (x := top m N d) (by omega) (hf N d hn hd).1 hq).2.mpr
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < L+2)).trans_lt h')

theorem Exact.real {m k u v : ℕ} {f : ℕ → ℕ → ℕ} (h : Exact m k f u v)
    (hm : 2 ≤ m) (hf : Statistic m f) (hv : 0 < v) :
    index m k f = (u:ℝ)/v := le_antisymm (h.2.real hm hf hv) (h.1.real hm hf hv)

end Steps.Spacing
