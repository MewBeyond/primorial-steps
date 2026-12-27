import Steps.TwistedEstimate
import Steps.VonWindow
import Steps.RateFactors
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Orthogonality recovers a bound simultaneous over all reduced classes. -/

namespace Steps.Contour

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Inverse DirichletCharacter Finset
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

open Steps.Slope

variable {q : ℕ} [NeZero q]

lemma class_identity {r : ℕ} (hr : r.Coprime q) (n : ℕ) :
    (↑(phi q * piece q r 1 n - n) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ *
        (pref (↗χ * ↗Λ) n - residue χ * n) := by
  have hu := (ZMod.isUnit_iff_coprime r q).mpr hr
  have hv : IsUnit (r:ZMod q)⁻¹ :=
    ⟨⟨_,_,ZMod.inv_mul_of_unit _ hu,ZMod.mul_inv_of_unit _ hu⟩,rfl⟩
  have hp : ∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * (residue χ * n) =
      (n : ℂ) := by
    rw [sum_eq_single_of_mem (1 : DirichletCharacter ℂ q) (mem_univ _)]
    · simp [residue,MulChar.one_apply hv]
    · intro χ _ hχ
      simp [residue,hχ]
  simp only [mul_sub,sum_sub_distrib,hp,ofReal_sub,ofReal_natCast,ofReal_mul]
  congr 1
  simp only [piece,Nat.div_one,one_mul,ofReal_sum,pref,mul_sum,Pi.mul_apply,← mul_assoc]
  rw [sum_comm (s:=univ),phi,units_card,ofReal_natCast]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,sum_char_inv_mul_char_eq ℂ hu]
  simp only [eq_comm (a:=(r:ZMod q)),ZMod.natCast_eq_natCast_iff]
  split <;> simp

lemma class_error {τ : Line} {α : ℝ} (hl : τ.val < α) (hu : α ≤ 1) (h : RightOf τ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ r : ℕ, r.Coprime q →
      |phi q * piece q r 1 n - n| ≤ C * (n:ℝ)^α := by
  choose K hK hk using fun χ => twist_bound h χ hl hu
  refine ⟨∑ χ, K χ,sum_nonneg (fun χ _ => hK χ),?_⟩
  intro n hn r hr
  rw [← Real.norm_eq_abs,← Complex.norm_real,class_identity hr n,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hk χ n hn)

end

end Steps.Contour
