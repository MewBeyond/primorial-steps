import Steps.ReturnBand
import Steps.SieveRigid

/-! Two different prime squares select at most one class modulo their product. -/

namespace Steps.Returns

open Finset Filter Steps.Sieve
open scoped Classical BigOperators

noncomputable section

variable {m n p q s t X Y U V H D i j r : ℕ} {c δ : ℝ}

lemma congruent_count {S : Finset ℕ} (hx : ∀ i ∈ S, i ≤ X)
    (he : ∀ i ∈ S, ∀ j ∈ S, i ≡ j [MOD D]) : S.card ≤ X/D+1 := by
  refine le_trans ?_ (card_range (X/D+1)).le
  refine card_le_card_of_injOn (fun i => i/D) ?_ ?_
  · exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hx _ hi)))
  intro i hi j hj h
  exact (Nat.mod_add_div i D).symm.trans
    ((congrArg₂ (·+·) (he i hi j hj) (congrArg (D*·) h)).trans (Nat.mod_add_div j D))

lemma pair_bound (hy : 0 < Y) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hl : Y < p) (hr : Y < q) (u v : ℕ) :
    ((belowSet X u (p^2) ∩ belowSet X v (q^2)).card:ℝ) ≤ (X:ℝ)/(Y:ℝ)^4+1 := by
  let S := belowSet X u (p^2) ∩ belowSet X v (q^2)
  have hh : S.card ≤ X/(p^2*q^2)+1 := by
    refine congruent_count (fun _ hi =>
      (mem_Icc.mp (mem_filter.mp (mem_inter.mp hi).1).1).2) ?_
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_inter.mp hi
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    exact (Nat.modEq_and_modEq_iff_modEq_mul
      ((((Nat.coprime_primes hp hq).mpr hne).pow_left 2).pow_right 2)).mp
      ⟨(mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm,
       (mem_filter.mp hi').2.1.trans (mem_filter.mp hj').2.1.symm⟩
  have ht : Y^4 ≤ p^2*q^2 := by
    rw [show Y^4=Y^2*Y^2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hl.le _) (Nat.pow_le_pow_left hr.le _)
  have hv := hh.trans (Nat.add_le_add_right (Nat.div_le_div_left ht (by positivity)) _)
  have he : ((X/Y^4:ℕ):ℝ) ≤ (X:ℝ)/(Y:ℝ)^4 :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self X (Y^4))
  exact (le_trans (by exact_mod_cast hv : (S.card:ℝ) ≤ ((X/Y^4:ℕ):ℝ)+1)
    (add_le_add_right he 1))

def failed (X s t : ℕ) := (Icc 1 X).filter (fun n => Squarefree n ∧ ¬ Squarefree (affine s t n))

lemma selected_class (hp : p.Prime) (hd : ¬p^2 ∣ t*s^2) (X : ℕ) :
    ∃ r, ¬p^2 ∣ r ∧ belowSet X r (p^2) ⊆ failed X s t := by
  have hx : ¬ (∀ r : ℕ, p^2 ∣ affine s t r → p^2 ∣ r) := fun hh => hd (affine_dvd hp hh)
  push_neg at hx
  obtain ⟨r,hr,hn⟩ := hx
  refine ⟨r,hn,fun n hh => ?_⟩
  obtain ⟨hh,he,hf⟩ := mem_filter.mp hh
  refine mem_filter.mpr ⟨hh,hf,fun h => ?_⟩
  apply Nat.squarefree_iff_prime_squarefree.mp h p hp
  rw [← pow_two]
  exact Nat.dvd_of_mod_eq_zero ((affine_respects s t _ n r he).trans
    (Nat.modEq_zero_iff_dvd.mpr hr))


end

end Steps.Returns
