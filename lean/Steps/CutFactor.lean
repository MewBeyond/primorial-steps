import Steps.CutChoice

/-! After the exceptional order is removed, the two summands in each factor have separated moduli. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open DirichletCharacter

def surcharge (p : ℕ) : ℝ := ((p:ℝ) / (p-1:ℝ))^2

lemma surcharge_ge {p : ℕ} (hp : p.Prime) : 1 ≤ surcharge p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact one_le_pow₀ ((one_le_div (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith))

lemma one_sided_vectors {x y : ℂ} {p : ℕ} (hp : p.Prime)
    (h : (p:ℝ) * ‖y‖ ≤ ‖x‖) :
    ‖x‖ + ‖y‖ ≤ surcharge p * ‖x-y‖ := by
  have hv : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hr := (le_abs_self _).trans (abs_norm_sub_norm_le x y)
  have h1 : ((p:ℝ)-1)*(‖x‖+‖y‖) ≤ ((p:ℝ)+1)*‖x-y‖ := by
    nlinarith only [h,hr,mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (p:ℝ))]
  refine le_trans ((le_div_iff₀' (by linarith : 0 < (p:ℝ)-1)).mpr h1) ?_
  rw [mul_div_right_comm,surcharge]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have ht : 0 < (p:ℝ)-1 := by linarith
  rw [div_pow,sq ((p:ℝ)-1),← div_div,div_le_div_iff_of_pos_right ht,le_div_iff₀ ht]
  nlinarith

def levelTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (p : ℕ) :=
  1 - atom χ s p

def cutTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (s w : ℂ) (p : ℕ) :=
  (p:ℂ)^w - atom χ s p

variable {q p : ℕ} (χ : DirichletCharacter ℂ q)

lemma prime_atom {s : ℂ} (hp : p.Prime) (hn : ¬ p ∣ q) :
    ‖atom χ s p‖ = (p:ℝ)^(-s.re) := by
  have hu := (ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr hn)
  have ht : ‖χ p‖ = 1 := by rw [← hu.unit_spec,χ.unit_norm_eq_one]
  rw [atom,norm_mul,ht,one_mul,← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos),Complex.neg_re]

lemma prime_ratio {s w : ℂ} (hw : GoodOrder s w) (hp : p.Prime) (hn : ¬ p ∣ q) :
    (p:ℝ) * ‖atom χ s p‖ ≤ ‖(p:ℂ)^w‖ ∨
      (p:ℝ) * ‖(p:ℂ)^w‖ ≤ ‖atom χ s p‖ := by
  have ht : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [prime_atom χ hp hn,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos ht]
  rcases hw with rfl|hw
  · left
    rw [Complex.sub_re,Complex.one_re,show 1-s.re = -s.re+1 by ring,
      Real.rpow_add_one ht.ne',mul_comm]
  right
  rw [mul_comm,← Real.rpow_add_one ht.ne']
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)

lemma cut_vector_bound {s w : ℂ} (hw : GoodOrder s w) (hp : p.Prime) (hn : ¬ p ∣ q) :
    ‖(p:ℂ)^w‖ + ‖atom χ s p‖ ≤ surcharge p * ‖cutTerm χ s w p‖ := by
  rcases prime_ratio χ hw hp hn with h|h
  · exact one_sided_vectors hp h
  rw [add_comm,cutTerm,norm_sub_rev]
  exact one_sided_vectors hp h

lemma cut_nonzero {s w : ℂ} (hw : GoodOrder s w) (hp : p.Prime) (hn : ¬ p ∣ q) :
    cutTerm χ s w p ≠ 0 := by
  intro he
  have hv := cut_vector_bound χ hw hp hn
  rw [he,norm_zero,mul_zero,prime_atom χ hp hn] at hv
  have hh : 0 < (p:ℝ)^(-s.re) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  linarith [norm_nonneg ((p:ℂ)^w)]

end

end Steps.Inverse
