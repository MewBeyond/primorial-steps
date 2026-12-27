import Steps.FactorialLoss

/-! Divide differences after choosing an index of maximal exponent. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid

lemma deflate (F : ℤ[X]) (x y : ℤ) :
    F.eval y-F.eval x = (y-x)*eval y (F /ₘ (X-C x)) := by
  have h := modByMonic_add_div F (monic_X_sub_C x)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  have he := congrArg (fun P : ℤ[X] => P.eval y) h
  simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C] at he
  exact sub_eq_iff_eq_add.mpr (he.symm.trans (add_comm ..))

lemma remove_pivot {s : Finset ℕ} {T p a : ℕ} {e : ℕ → ℕ} {F : ℤ[X]}
    (hp : p.Prime) (x : ℤ) (hs : s ⊆ range T) (ha : a ∈ s)
    (he : ∀ i ∈ s, e i ≤ e a)
    (hd : ∀ i ∈ s, p^(e i) ∣ (F.eval (x+i)).natAbs) :
    ∃ r : ℕ → ℕ, (∀ i ∈ s.erase a, r i ≤ e i ∧
      p^(r i) ∣ (eval (x+i) (F /ₘ (X-C (x+a)))).natAbs) ∧
    (∏ i ∈ s.erase a, p^(e i)) ∣ T.factorial^2 * (∏ i ∈ s.erase a, p^(r i)) := by
  let d (i : ℕ) := ((i:ℤ)-a).natAbs
  let r (i : ℕ) := e i-(d i).factorization p
  refine ⟨r,fun i hi => ⟨Nat.sub_le ..,?_⟩,?_⟩
  · obtain ⟨hn,h⟩ := mem_erase.mp hi
    have ht := dvd_trans (pow_dvd_pow p (he i h)) (hd a ha)
    have h₁ := hd i h
    rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs] at ht h₁
    have h₂ := dvd_sub h₁ ht
    rw [deflate,add_sub_add_left_eq_sub] at h₂
    rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast,Int.natAbs_mul] at h₂
    exact residual hp (show d i ≠ 0 by unfold d;omega) h₂
  refine dvd_trans (b := ∏ i ∈ s.erase a, d i * p^(r i)) ?_ ?_
  · refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    have he' : e i ≤ (d i).factorization p+r i := by unfold r;omega
    exact (pow_dvd_pow p he').trans (by rw [pow_add];exact Nat.mul_dvd_mul (Nat.ordProj_dvd ..) (dvd_refl _))
  rw [prod_mul_distrib]
  exact Nat.mul_dvd_mul (distances hs ha) (dvd_refl _)

end Steps.Factors
