import Steps.CurveMultiple
import Steps.BoxVander

/-! A finite arithmetic criterion for the existence of a bounded-degree curve. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

open Matrix

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {U V M a b X : ℤ} {j i k d n l r : ℕ}

def dependent (r n : ℕ) (S : Finset ι) (u y : ι → ℤ) :=
  ∀ w : Fin n → ι, (∀ i, w i ∈ S) → (raw r u y w).det = 0

lemma mon_le {x t : ℤ} (hx : |x| ≤ U) (ht : |t| ≤ V) (r k : ℕ) :
    |mon x t r k| ≤ U^udeg r k*V^vdeg r k := by
  have hu := (abs_nonneg _).trans hx
  rw [mon,abs_mul,abs_pow,abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
    (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity) (by positivity)

lemma det_size (r : ℕ) (hx : ∀ i ∈ S, |u i| ≤ U) (ht : ∀ i ∈ S, |y i| ≤ V)
    (w : Fin n → ι) (hw : ∀ i, w i ∈ S) :
    |(raw r u y w).det| ≤ (n.factorial:ℤ)*
      U^(∑ k : Fin n, udeg r k.val)*V^(∑ k : Fin n, vdeg r k.val) := by
  have h := det_columns (raw r u y w) (fun k => U^udeg r k.val*V^vdeg r k.val)
    (fun i k => mon_le (hx _ (hw i)) (ht _ (hw i)) _ _)
  rwa [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,← mul_assoc] at h

set_option exponentiation.threshold 4096

lemma computed_multiple (r s : ℕ) (hn : n = offset r (s+1))
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (w : Fin n → ι) (hw : ∀ i, w i ∈ S) :
    b^(∑ k : Fin n, depth r k.val) ∣ (raw r u y w).det := by
  subst n
  exact high_multiple r s he w hw

theorem rank_drop (hx : ∀ i ∈ S, |u i| ≤ U) (ht : ∀ i ∈ S, |y i| ≤ V)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hv : ((253:ℕ).factorial:ℤ)*U^3003*V^1485 < b^1045) :
    dependent 12 253 S u y := by
  intro w hw
  have hd := computed_multiple (n:=253) 12 10 rfl he w hw
  have hb := det_size 12 hx ht w hw
  obtain ⟨h₁,h₂,h₃⟩ := totals
  rw [h₁,h₂] at hb
  rw [h₃] at hd
  exact vanish hd (hb.trans_lt hv)


end

end Steps.Curve
