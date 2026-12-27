import Steps.BoxRows

/-! Polynomial graphs of degree at most three force divisibility of a six-point Vandermonde determinant. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

def equation (a b X T u y : ℤ) := b ∣ (X+u)^2*(y+T) - a

lemma lift_poly (a X T D : ℤ) (p : ℕ → ℤ) :
    ∃ v : Fin 6 → ℤ, ∀ x : ℤ, ∑ i, x^(i:Fin 6).val * v i =
      (X+x)^2*(D*T-valAt 4 p x)-D*a := by
  let w := D*T-p 0
  refine ⟨![X^2*w-D*a,2*X*w-X^2*p 1,w-2*X*p 1-X^2*p 2,
    -p 1-2*X*p 2-X^2*p 3,-p 2-2*X*p 3,-p 3],fun x => ?_⟩
  norm_num [Fin.sum_univ_succ,valAt,sum_range_succ,w]
  ring

lemma det_evaluation {n : ℕ} (x : Fin n → ℤ) (v : Fin n → ℤ) {d : ℤ}
    (hd : ∀ i, d ∣ ∑ j, (x i)^(j:Fin n).val * v j) (z : ℤ) :
    d ∣ (vandermonde x).det * ∑ j, z^(j:Fin n).val*v j := by
  have h (i) : d ∣ (vandermonde x *ᵥ v) i := hd i
  rw [mul_sum]
  refine dvd_sum fun i _ => ?_
  rw [mul_left_comm]
  exact dvd_mul_of_dvd_right (det_cancel h _) _

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a b X T : ℤ} {p q : ℕ → ℤ}

theorem polynomial_modulus (hc : IsCoprime b a)
    (h : ∀ i ∈ S, equation a b X T (u i) (y i))
    (hr : ∀ i ∈ S, valAt 4 p (u i) + y i * valAt 1 q (u i) = 0)
    (hq : q 0 ≠ 0) {w : Fin 6 → ι} (hw : ∀ i, w i ∈ S) :
    b ∣ (vandermonde (u ∘ w)).det := by
  obtain ⟨v,hv⟩ := lift_poly a X T (q 0) p
  have he (i) : q 0 * b ∣ ∑ j, (u (w i))^(j:Fin 6).val * v j := by
    have hl := hr _ (hw i)
    rw [val_one] at hl
    have hd := mul_dvd_mul_left (q 0) (h _ (hw i) : b ∣ _)
    rw [hv,show valAt 4 p (u (w i)) = -y (w i)*q 0 by linarith]
    exact hd.trans (dvd_of_eq (by ring))
  have hd := det_evaluation (u ∘ w) v he (-X)
  rw [hv,add_neg_cancel,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_sub,
    mul_neg,dvd_neg,mul_left_comm] at hd
  exact hc.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left hq).mp hd)


end

end Steps.Box
