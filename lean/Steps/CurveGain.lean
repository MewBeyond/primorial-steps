import Steps.CurveModEq
import Steps.CurveVander
import Steps.CurveLift
import Steps.BoxMultiple
import Steps.BoxVander
import Mathlib.RingTheory.Coprime.Lemmas

/-! The original ten columns gain forty-five powers of the auxiliary prime on a smooth class. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {M : ℤ} {g : ℕ → ℤ → ℤ}
  {x t z v c p : ℤ} {n j e i k : ℕ}

lemma lifted_entry {f : ℤ → ℤ} (hf : IntegralPoly f) (k : ℕ) :
    IntegralPoly (fun z => entry z (f z) k) := by
  by_cases hk : k < 4
  · simp only [entry,if_pos hk]
    exact identity_poly.pow _
  simp only [entry,if_neg hk]
  exact hf.mul (identity_poly.pow _)

lemma columns_dvd {d : ℕ} (h : 0 < d) (v : Fin d → ℤ)
    {f : ℤ → ℤ} (hf : IntegralPoly f) :
    (Matrix.vandermonde v).det ∣
      (Matrix.of fun i (j : Fin d) => entry (v i) (f (v i)) j.val).det :=
  Steps.Curve.evaluation h v (fun j z => entry z (f z) j.val) (fun j => lifted_entry hf j.val)

theorem gain (hf : Family (n+1) g)
    (h : ∀ i ∈ S, form (n+1) g (u i) (y i) = 0)
    (hu : ∀ i ∈ S, u i ≡ x [ZMOD p])
    (hy : ∀ i ∈ S, y i ≡ t [ZMOD p])
    (hc : IsCoprime p (form n (diff g) x t))
    {w : Fin 10 → ι} (hw : ∀ i, w i ∈ S) : p^45 ∣ (table u y w).det := by
  obtain ⟨f,hf',he⟩ := local_lift hf h hu hy hc 44
  let v := u ∘ w
  have hv : ∀ i j, v i ≡ v j [ZMOD p] :=
    fun i j => (hu _ (hw i)).trans (hu _ (hw j)).symm
  have heval := columns_dvd (d:=10) (by decide) v hf'
  have hd := (residue_vander hv).trans heval
  refine det_respects ?_ hd
  intro i j
  change entry (v i) (f (v i)) j.val ≡ entry (u (w i)) (y (w i)) j.val [ZMOD p^45]
  by_cases hj : j.val < 4
  · simp only [entry,if_pos hj,v,Function.comp_apply,Int.ModEq.refl]
  simp only [entry,if_neg hj]
  exact (he _ (hw i)).mul_right _

theorem flat_on_class {a b X : ℤ} (hf : Family (n+1) g)
    (h : ∀ i ∈ S, form (n+1) g (u i) (y i) = 0)
    (hu : ∀ i ∈ S, u i ≡ x [ZMOD p]) (hy : ∀ i ∈ S, y i ≡ t [ZMOD p])
    (hc : IsCoprime p (form n (diff g) x t)) (hp : IsCoprime p b)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hv : ∀ w : Fin 10 → ι, (∀ i, w i ∈ S) → |(table u y w).det| < b^4*p^45) :
    Flat 10 S u y := by
  intro w hw
  have hd := multiple (by decide) (.inr rfl) he hw
  rw [four_cols] at hd
  exact vanish (hp.symm.pow.mul_dvd hd (gain hf h hu hy hc hw)) (hv _ hw)


end

end Steps.Curve
