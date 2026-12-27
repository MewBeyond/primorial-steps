import Steps.VonWindow
import Steps.LinearTransfer
import Steps.ZeroCriterion

/-! The upper envelope for the sum over all classes is a sum of ordinary
    Chebyshev functions at finitely many scales. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope DirichletCharacter
open scoped ArithmeticFunction.vonMangoldt LSeries.notation

def scaleSum (b : ℕ) : ℝ := ∑ j ∈ units b, (j:ℝ)⁻¹

def envelope (b n : ℕ) := (∑ j ∈ units b, psi (n/j)) - scaleSum b * n

def multiplier (b : ℕ) := truncation (1 : DirichletCharacter ℂ 1) b

lemma envelope_linear (b : ℕ) : LinearBound (envelope b) := by
  have hc : 0 ≤ scaleSum b := sum_nonneg fun _ _ => by positivity
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨(units b).card * Real.log 4 + scaleSum b,by positivity,?_⟩
  intro n _
  have hm : (∑ j ∈ units b, psi (n/j)) ≤ ∑ _j ∈ units b, Real.log 4 * n :=
    sum_le_sum fun j _ => (psi_bounds _).2.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.div_le_self n j)) hl)
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hm
  rw [envelope,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => (psi_bounds _).1)]
    exact hm
  · exact le_of_eq (Real.norm_of_nonneg (by positivity))

lemma multiplier_one (b : ℕ) : multiplier b 1 = (scaleSum b : ℂ) := by
  simp [multiplier,truncation,scaleSum,MulChar.one_apply (isUnit_of_subsingleton _),
    Complex.cpow_neg]

lemma envelope_eq (b : ℕ) : complexSeq (envelope b) =
    err (combined (1 : DirichletCharacter ℂ 1) b ↗Λ) (scaleSum b) := by
  funext n
  simp [complexSeq,envelope,err,combined,pref,psi,
    MulChar.one_apply (isUnit_of_subsingleton _)]

lemma envelope_transform (b : ℕ) {s : ℂ} (hs : 1 < s.re) :
    transform (complexSeq (envelope b)) s + (scaleSum b : ℂ)*riemannZeta s =
      multiplier b s * (-deriv riemannZeta s / riemannZeta s) := by
  have hu := linear_kernel (envelope_linear b) hs
  have hv := linear_boundary (envelope_linear b) hs
  rw [envelope_eq] at hu hv ⊢
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  exact factorization_of_limits _ _ _ _ hs hu hv (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)

end

end Steps.Inverse
