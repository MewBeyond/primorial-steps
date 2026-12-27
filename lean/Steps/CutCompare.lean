import Steps.CutFactor

/-! Order the constant and power factors uniformly outside a fixed finite set. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def LargeEnough (s : ℂ) (N : ℕ) : Prop :=
  ∀ p ≥ N, (p:ℝ)^(-s.re) ≤ 1/4 ∧ 4 ≤ (p:ℝ)^(1-s.re)

lemma large_enough {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    ∃ N, LargeEnough s N := by
  have h1 := (tendsto_rpow_neg_atTop hl).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h2 := (tendsto_rpow_atTop (sub_pos.mpr hr)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact eventually_atTop.mp ((h1.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/4))).and
    (h2.eventually (eventually_ge_atTop 4)))

def NewFactors (q N : ℕ) (S : Finset ℕ) :=
  ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ q ∧ N ≤ p

variable {q N : ℕ} {s w : ℂ} {S : Finset ℕ} (χ : DirichletCharacter ℂ q)

lemma norm_nat_complex {p : ℕ} (hp : 0 < p) (w : ℂ) : ‖(p:ℂ)^w‖ = (p:ℝ)^w.re := by
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp)]

lemma level_ne (hN : LargeEnough s N) (hS : NewFactors q N S) :
    ∏ p ∈ S, levelTerm χ s p ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro p hp
  obtain ⟨h,i,j⟩ := hS p hp
  have hh : ‖atom χ s p‖ ≤ 1/4 := (prime_atom χ h i).le.trans (hN p j).1
  intro he
  rw [← sub_eq_zero.mp (show 1 - atom χ s p = 0 from he),norm_one] at hh
  norm_num at hh

lemma compare_growing (hN : LargeEnough s N) (hS : NewFactors q N S) :
    ‖∏ p ∈ S, levelTerm χ s p‖ ≤ ‖∏ p ∈ S, cutTerm χ s (1-s) p‖ := by
  rw [norm_prod,norm_prod]
  refine prod_le_prod (fun _ _ => norm_nonneg _) (fun p hp => ?_)
  obtain ⟨h,i,j⟩ := hS p hp
  have hh : ‖atom χ s p‖ ≤ 1/4 := (prime_atom χ h i).le.trans (hN p j).1
  have hm := norm_sub_le (1:ℂ) (atom χ s p)
  have hr := (le_abs_self _).trans (abs_norm_sub_norm_le ((p:ℂ)^(1-s)) (atom χ s p))
  rw [norm_nat_complex h.pos,Complex.sub_re,Complex.one_re] at hr
  rw [norm_one] at hm
  unfold levelTerm cutTerm
  linarith [(hN p j).2]

lemma compare_shrinking (hN : LargeEnough s N) (hS : NewFactors q N S)
    (hw : w.re ≤ -s.re-1) :
    ‖∏ p ∈ S, cutTerm χ s w p‖ ≤ ‖∏ p ∈ S, levelTerm χ s p‖ := by
  rw [norm_prod,norm_prod]
  refine prod_le_prod (fun _ _ => norm_nonneg _) (fun p hp => ?_)
  obtain ⟨h,i,j⟩ := hS p hp
  have hh : ‖atom χ s p‖ ≤ 1/4 := (prime_atom χ h i).le.trans (hN p j).1
  have hh' : ‖(p:ℂ)^w‖ ≤ 1/4 := by
    rw [norm_nat_complex h.pos]
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h.one_le)
      (by linarith : w.re ≤ -s.re)).trans (hN p j).1
  have hm := norm_sub_le ((p:ℂ)^w) (atom χ s p)
  have hr := (le_abs_self _).trans (abs_norm_sub_norm_le (1:ℂ) (atom χ s p))
  rw [norm_one] at hr
  unfold levelTerm cutTerm
  linarith

end

end Steps.Inverse
