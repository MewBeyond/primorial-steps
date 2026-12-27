import Steps.BoxDivide
import Steps.BoxLevels

/-! The certificate grows at most polynomially in the original box dimensions. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {M : ℤ} {p q : ℕ → ℤ} {j : ℕ} {K : ℕ}

def Charges (M : ℤ) (K : ℕ) :=
  ∀ D : ℤ, D ≠ 0 → |D| ≤ M^1000 → D.natAbs.divisors.card ≤ K

lemma val_size (hm : 10 ≤ M) (hq : Small M q) {x : ℤ} (hx : |x| ≤ M) {n : ℕ}
    (hn : n ≤ 6) : |valAt n q x| ≤ M^76 := by
  have hm' : 1 ≤ M := by omega
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range n, M^75 := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [abs_mul,abs_pow]
      have hv := (pow_le_pow_left₀ (abs_nonneg _) hx i).trans
        (pow_le_pow_right₀ hm' (by omega : i ≤ 5))
      exact (mul_le_mul hv (hq i) (abs_nonneg _) (by positivity)).trans_eq
        (pow_add M 5 70).symm
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,pow_succ' M 75]
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

lemma certificate_bound (h : Fits S u y M) (hj : j+1 ≤ 5) (hq : Small M q)
    {a : Fin (4+(j+1)) → ι} (ha : ∀ i, a i ∈ S) :
    |certificate a u q| ≤ M^1000 := by
  have hm : 1 ≤ M := by linarith [h.1]
  rw [certificate,abs_mul,abs_mul,abs_prod]
  have hu := hq (j+1)
  refine (mul_le_mul (mul_le_mul hu hu (abs_nonneg _) (by positivity))
    (Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      (fun i _ => val_size h.1 hq (h.2 _ (ha i)).1 (by omega : j+2 ≤ 6)))
    (by positivity) (by positivity)).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ hm (by omega)

theorem count_divisors (h : Fits S u y M) (hj : j+1 ≤ 5) (hc : Charges M K)
    (hu : Set.InjOn u (S : Set ι)) (hr : Relation S u y (j+1) p q)
    (hq : Small M q) (h₀ : q (j+1) ≠ 0)
    {a : Fin (4+(j+1)) → ι} (ha : ∀ i, a i ∈ S)
    (hlead : q (j+1) = (table u y a).det)
    (hv : ∀ z ∈ S, valAt (j+2) q (u z) ≠ 0) :
    S.card ≤ K * 10 := by
  have hd : certificate a u q ≠ 0 := mul_ne_zero (mul_ne_zero h₀ h₀)
    (prod_ne_zero_iff.mpr fun i _ => hv _ (ha i))
  exact (divisor_levels hu h₀ (Nat.succ_pos _) hd
    (fun _ hz => fixed_divisor hr ha hlead hz)).trans
      (Nat.mul_le_mul (hc _ hd (certificate_bound h hj hq ha)) (by omega))


end

end Steps.Box
