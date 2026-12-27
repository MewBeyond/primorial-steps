import Steps.BlockProduct

/-! Save one value per distinct prime. This also handles primes dividing the discriminant. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid

lemma representatives {T V : ℕ} {v : ℕ → ℕ} (ht : 0 < T)
    (hv : ∀ i ∈ range T, 0 < v i ∧ v i ≤ V) :
    ∃ P : ℕ, 0 < P ∧ P ≤ V^(∏ i ∈ range T,v i).primeFactors.card ∧
      ∀ p ∈ (∏ i ∈ range T,v i).primeFactors, ∀ i ∈ range T, p^(v i).factorization p ∣ P := by
  have h (p : ℕ) := exists_max_image (range T) (fun i => (v i).factorization p)
    (nonempty_range_iff.mpr ht.ne')
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice h
  let S := (∏ i ∈ range T,v i).primeFactors
  refine ⟨∏ p ∈ S,v (a p),prod_pos (fun p _ => (hv _ (ha p).1).1),?_,fun p hp i hi => ?_⟩
  · rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => (hv _ (ha p).1).2)
  exact ((pow_dvd_pow p ((ha p).2 i hi)).trans (Nat.ordProj_dvd _ _)).trans
    (dvd_prod_of_mem (fun p => v (a p)) hp)

lemma saved_product (F : ℤ[X]) (x : ℤ) {T V : ℕ} (ht : 0 < T)
    (hv : ∀ i ∈ range T, 0 < (F.eval (x+i)).natAbs ∧ (F.eval (x+i)).natAbs ≤ V) :
    ∃ P : ℕ, 0 < P ∧ P ≤ V^(∏ i ∈ range T,(F.eval (x+i)).natAbs).primeFactors.card ∧
      (∏ i ∈ range T,(F.eval (x+i)).natAbs) ∣ (T.factorial^2*P)^F.natDegree *
        F.leadingCoeff.natAbs^T := by
  let v (i : ℕ) := (F.eval (x+i)).natAbs
  obtain ⟨P,hp,hl,hm⟩ := representatives (v := v) ht hv
  refine ⟨P,hp,hl,(Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr (fun p k h hd => ?_)⟩
  by_cases hk : k = 0
  · simp [hk]
  have he : ∀ i ∈ range T, v i ≠ 0 := fun i hi => (hv i hi).1.ne'
  have hn := prod_ne_zero_iff.mpr he
  have hh := mem_primeFactors.mpr ⟨h,(dvd_pow_self p hk).trans hd,hn⟩
  have hx := block_local F x h (Subset.refl (range T))
    (fun i _ => Nat.ordProj_dvd (v i) p) (hm p hh)
  rw [prod_pow_eq_pow_sum] at hx
  refine dvd_trans (pow_dvd_pow p ?_) hx
  rw [← Nat.factorization_prod_apply he]
  exact (h.pow_dvd_iff_le_factorization hn).mp hd

end Steps.Factors
