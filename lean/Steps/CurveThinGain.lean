import Steps.CurveTilt
import Steps.CurveCover

/-! The auxiliary-prime divisibility for either narrow determinant. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {M : ℤ} {g : ℕ → ℤ → ℤ}
  {x t z v c p : ℤ} {n j e i k : ℕ}

lemma thin_vander {d e : ℕ} (hc : ∑ i : Fin d, (Ioi i).card = e) {v : Fin d → ℤ} (h : ∀ i j, v i ≡ v j [ZMOD p]) :
    p^e ∣ (vandermonde v).det := by
  rw [det_vandermonde,← hc,← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [← prod_const]
  exact prod_dvd_prod_of_dvd _ _ (fun j _ => Int.modEq_iff_dvd.mp (h i j))


lemma lifted_thin {f : ℤ → ℤ} (hf : IntegralPoly f) (k : ℕ) :
    IntegralPoly (fun z => thin z (f z) k) := by
  by_cases hk : k < 3
  · simp only [thin,if_pos hk]
    exact identity_poly.pow _
  simp only [thin,if_neg hk]
  exact hf.mul (identity_poly.pow _)

lemma thin_dvd {d : ℕ} (h : 0 < d) (v : Fin d → ℤ)
    {f : ℤ → ℤ} (hf : IntegralPoly f) :
    (Matrix.vandermonde v).det ∣
      (Matrix.of fun i (j : Fin d) => thin (v i) (f (v i)) j.val).det :=
  Steps.Curve.evaluation h v (fun j z => thin z (f z) j.val) (fun j => lifted_thin hf j.val)

theorem thin_gain {d : ℕ} (hd : 0 < d) (ht : ∑ i : Fin d, (Ioi i).card = e+1) (hf : Family (n+1) g)
    (h : ∀ i ∈ S, form (n+1) g (u i) (y i) = 0)
    (hu : ∀ i ∈ S, u i ≡ x [ZMOD p])
    (hy : ∀ i ∈ S, y i ≡ t [ZMOD p])
    (hc : IsCoprime p (form n (diff g) x t))
    {w : Fin d → ι} (hw : ∀ i, w i ∈ S) : p^(e+1) ∣ (narrow u y w).det := by
  obtain ⟨f,hf',he⟩ := local_lift hf h hu hy hc e
  let v := u ∘ w
  have hv : ∀ i j, v i ≡ v j [ZMOD p] :=
    fun i j => (hu _ (hw i)).trans (hu _ (hw j)).symm
  have heval := thin_dvd hd v hf'
  have hd := (thin_vander ht hv).trans heval
  refine det_respects ?_ hd
  intro i j
  change thin (v i) (f (v i)) j.val ≡ thin (u (w i)) (y (w i)) j.val [ZMOD p^(e+1)]
  by_cases hj : j.val < 3
  · simp only [thin,if_pos hj,v,Function.comp_apply,Int.ModEq.refl]
  simp only [thin,if_neg hj]
  exact (he _ (hw i)).mul_right _


end

end Steps.Curve
