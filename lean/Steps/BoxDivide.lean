import Steps.BoxDifference

/-! One fixed nonzero integer is divisible by all denominator values. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {p q : ℕ → ℤ} {j : ℕ}

lemma divide_transfer {a b c t : ℤ} (h : a ∣ b*t) (h' : b ∣ c-a) : a ∣ c*t := by
  obtain ⟨v,hv⟩ := h'
  rw [show c=a+v*b by linarith,add_mul,mul_assoc]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

def certificate (a : Fin (4+(j+1)) → ι) (u : ι → ℤ) (q : ℕ → ℤ) :=
  q (j+1) * q (j+1) * ∏ k, valAt (j+2) q (u (a k))

lemma fixed_divisor (hr : Relation S u y (j+1) p q)
    {a : Fin (4+(j+1)) → ι} (ha : ∀ i, a i ∈ S)
    (hlead : q (j+1) = (table u y a).det)
    {z : ι} (hz : z ∈ S) : valAt (j+2) q (u z) ∣ certificate a u q := by
  obtain ⟨v,hv,hh⟩ := hr.reduce hz
  let D := ∏ k, valAt (j+2) q (u (a k))
  let r := valAt (j+2) q (u z)
  have hd (k) : r ∣ (table u y a *ᵥ (D • v)) k := by
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
    have he : r ∣ (u (a k)-u z)*((table u y a *ᵥ v) k) := by
      rw [hh a k (ha k)]
      exact dvd_mul_left _ _
    have h₁ := divide_transfer he (val_dvd (j+2) q (u (a k)) (u z))
    exact h₁.trans (mul_dvd_mul_right (dvd_prod_of_mem _ (mem_univ k)) _)
  have ht := det_cancel hd (Fin.last (4+j))
  rw [Pi.smul_apply,smul_eq_mul,hv,← hlead,mul_comm D,← mul_assoc] at ht
  exact ht


end

end Steps.Box
