import Steps.CurveFunction
import Mathlib.Algebra.Polynomial.Roots

/-! A common congruence class of inputs supplies a triangular exponent, regardless of the degrees. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

open Matrix Polynomial

variable {n : ℕ} {p : ℤ}

lemma low_representative (hn : 0 < n) (v : Fin n → ℤ) (P : Polynomial ℤ) :
    ∃ Q : Polynomial ℤ, Q.natDegree < n ∧ ∀ i, Q.eval (v i) = P.eval (v i) := by
  let A := ∏ i, (Polynomial.X - C (v i))
  have hm : A.Monic := monic_prod_X_sub_C v univ
  have ha : A.natDegree = n := by
    unfold A
    rw [natDegree_finset_prod_X_sub_C_eq_card,card_univ,Fintype.card_fin]
  have he : A ≠ 1 := fun h => by rw [h,natDegree_one] at ha;omega
  refine ⟨P %ₘ A,(natDegree_modByMonic_lt P hm he).trans_eq ha,fun i => ?_⟩
  have hv : A.eval (v i) = 0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_prod_of_mem
      (fun j => Polynomial.X-C (v j)) (mem_univ i)) (by simp)
  rw [modByMonic_eq_sub_mul_div P hm,eval_sub,eval_mul,hv,zero_mul,sub_zero]

lemma evaluate_low (v : Fin n → ℤ) (Q : Fin n → Polynomial ℤ) (h : ∀ j, (Q j).natDegree < n) :
    Matrix.of (fun i j => (Q j).eval (v i)) =
      vandermonde v * Matrix.of (fun (i j : Fin n) => (Q j).coeff i.val) := by
  ext i j
  simp_rw [Matrix.mul_apply,eval,of_apply,eval₂]
  simp only [vandermonde]
  have hs := supp_subset_range (h j)
  rw [sum_eq_of_subset _ (fun k => zero_mul ((v i)^k)) hs,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

lemma evaluation (hn : 0 < n) (v : Fin n → ℤ) (f : Fin n → ℤ → ℤ)
    (hf : ∀ i, IntegralPoly (f i)) :
    (vandermonde v).det ∣ (Matrix.of fun i j => f j (v i)).det := by
  choose P hP using hf
  choose Q hQ he using fun j => low_representative hn v (P j)
  have ht : (Matrix.of fun i j => f j (v i)) = Matrix.of fun i j => (Q j).eval (v i) := by
    ext i j
    simp only [of_apply,hP,he]
  rw [ht,evaluate_low v Q hQ,det_mul]
  exact dvd_mul_right _ _

lemma residue_vander {v : Fin 10 → ℤ} (h : ∀ i j, v i ≡ v j [ZMOD p]) :
    p^45 ∣ (vandermonde v).det := by
  have he : ∑ i : Fin 10, (Ioi i).card = 45 := by decide
  rw [det_vandermonde,← he,← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [← prod_const]
  exact prod_dvd_prod_of_dvd _ _ (fun j _ => Int.modEq_iff_dvd.mp (h i j))


end

end Steps.Curve
