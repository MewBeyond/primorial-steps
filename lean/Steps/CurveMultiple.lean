import Steps.CurveChange
import Steps.CurveSums
import Steps.BoxPoly

/-! Simultaneous extraction of the full predicted power of the modulus. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {U V M a b X : ℤ} {j i k d n l r : ℕ}

def raw (r : ℕ) (u y : ι → ℤ) (w : Fin n → ι) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => mon (u (w i)) (y (w i)) r k.val

def stage (r d : ℕ) (X a : ℤ) (u y : ι → ℤ) (w : Fin n → ι) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => lifted (u (w i)) (y (w i)) X a r d k.val

lemma det_stage (r d : ℕ) (X a : ℤ) (u y : ι → ℤ) (w : Fin n → ι) :
    (stage r d X a u y w).det = (raw r u y w).det := by
  induction d with
  | zero => simp [stage,raw,mon,lifted,layerTerm]
  | succ d ih =>
    have he : stage r (d+1) X a u y w = stage r d X a u y w * change r d n X a := by
      ext i k
      simp only [stage,change,of_apply,mul_apply]
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        lifted (u (w i)) (y (w i)) X a r d j * update r d X a j k.val)]
      exact (apply_update r d _ _ _ _ k.isLt).symm
    rw [he,det_mul,det_update,mul_one,ih]

theorem high_multiple (r s : ℕ)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (w : Fin (offset r (s+1)) → ι) (hw : ∀ i, w i ∈ S) :
    b^(∑ k : Fin (offset r (s+1)), depth r k.val) ∣ (raw r u y w).det := by
  rw [← det_stage r s X a,← prod_pow_eq_pow_sum,det_apply']
  refine dvd_sum fun σ _ => dvd_mul_of_dvd_right (prod_dvd_prod_of_dvd _ _ ?_) _
  intro k _
  have hv : depth r k.val ≤ s := (min_le_left _ _).trans
    (degrees (r:=r) (s:=s) k.isLt).1
  simp only [stage,of_apply,lifted,min_eq_right hv,layerTerm]
  have hh := he _ (hw (σ k))
  rw [equation,add_zero] at hh
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hh _) _


end

end Steps.Curve
