import Steps.CurveDerivative

/-! One inverse modulo p suffices for all lifts on a common smooth residue class. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {M : ℤ} {g : ℕ → ℤ → ℤ}
  {x t z v c p : ℤ} {n j e i k : ℕ}

lemma inverse_exists (h : IsCoprime p t) : ∃ c : ℤ, c*t ≡ 1 [ZMOD p] := by
  obtain ⟨a,c,ha⟩ := h
  exact ⟨c,Int.modEq_iff_dvd.mpr (by rw [show 1-c*t=a*p by linarith];exact dvd_mul_left _ _)⟩

lemma improve (h : z ≡ t [ZMOD p^(e+1)]) (ht : form (n+1) g x t = 0)
    (hc : c*form n (diff g) x t ≡ 1 [ZMOD p]) :
    z-c*form (n+1) g x z ≡ t [ZMOD p^(e+2)] := by
  have hz := h.of_dvd (dvd_pow_self p (Nat.succ_ne_zero _))
  obtain ⟨w,hw,he⟩ := delta hz n g x
  have hv := Int.modEq_iff_dvd.mp ((he.mul_left c).trans hc)
  rw [ht,sub_zero] at hw
  apply Int.modEq_iff_dvd.mpr
  rw [pow_succ,hw,show t-(z-c*((z-t)*w))=(t-z)*(1-c*w) by ring]
  exact mul_dvd_mul (Int.modEq_iff_dvd.mp h) hv

lemma local_lift (hf : Family (n+1) g)
    (h : ∀ i ∈ S, form (n+1) g (u i) (y i) = 0)
    (hu : ∀ i ∈ S, u i ≡ x [ZMOD p])
    (hy : ∀ i ∈ S, y i ≡ t [ZMOD p])
    (hc : IsCoprime p (form n (diff g) x t)) (e : ℕ) :
    ∃ f : ℤ → ℤ, IntegralPoly f ∧ ∀ i ∈ S, f (u i) ≡ y i [ZMOD p^(e+1)] := by
  obtain ⟨c,hc⟩ := inverse_exists hc
  induction e with
  | zero => exact ⟨fun _ => t,constant_poly _,fun i hi => by rw [pow_one];exact (hy i hi).symm⟩
  | succ e ih =>
    obtain ⟨f,hp,he⟩ := ih
    refine ⟨fun v => f v-c*form (n+1) g v (f v),
      hp.sub ((constant_poly _).mul (hf.apply hp)),fun i hi => ?_⟩
    exact improve (he i hi) (h i hi)
      (((form_respects hf.diff (hu _ hi) (hy _ hi)).mul_left c).trans hc)


end

end Steps.Curve
