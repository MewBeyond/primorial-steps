import Steps.DividePivot

/-! A bound at a single prime, with one common multiple of the individual prime powers. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid

lemma block_local (F : ℤ[X]) (x : ℤ) {s : Finset ℕ} {e : ℕ → ℕ} {T p P : ℕ}
    (hp : p.Prime) (hs : s ⊆ range T)
    (hd : ∀ i ∈ s, p^(e i) ∣ (F.eval (x+i)).natAbs)
    (hm : ∀ i ∈ s, p^(e i) ∣ P) :
    (∏ i ∈ s, p^(e i)) ∣ (T.factorial^2*P)^F.natDegree * F.leadingCoeff.natAbs^T := by
  induction F using (measure (fun f : ℤ[X] => f.natDegree)).wf.induction generalizing s e with
  | h F ih =>
    by_cases hh : F.natDegree = 0
    · have he : F = C F.leadingCoeff := by
        rw [← coeff_natDegree,hh];exact eq_C_of_natDegree_eq_zero hh
      apply dvd_mul_of_dvd_right
      have hv : (∏ i ∈ s, p^(e i)) ∣ ∏ _i ∈ s, F.leadingCoeff.natAbs := by
        refine prod_dvd_prod_of_dvd _ _ fun i hi => ?_
        have h := hd i hi
        rwa [he,eval_C] at h
      rw [prod_const] at hv
      exact hv.trans (pow_dvd_pow _ (by simpa using card_le_card hs))
    rcases s.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨a,ha,he⟩ := exists_max_image s e hn
    obtain ⟨r,hr,hu⟩ := remove_pivot hp x hs ha he hd
    let G := F /ₘ (X-C (x+a))
    have hdg : G.natDegree = F.natDegree-1 := by
      unfold G;rw [natDegree_divByMonic F (monic_X_sub_C _),natDegree_X_sub_C]
    have hg : G.leadingCoeff = F.leadingCoeff := leadingCoeff_divByMonic_X_sub_C F
      (natDegree_pos_iff_degree_pos.mp (by omega)).ne' _
    have h₀ : G.natDegree < F.natDegree := by omega
    have h₁ := ih G h₀ (erase_subset a s |>.trans hs) (e := r)
      (fun i hi => (hr i hi).2)
      (fun i hi => (pow_dvd_pow p (hr i hi).1).trans (hm i (mem_erase.mp hi).2))
    rw [hg] at h₁
    rw [← prod_erase_mul _ _ ha,show F.natDegree = G.natDegree+1 by omega,pow_succ]
    exact (Nat.mul_dvd_mul (hu.trans (Nat.mul_dvd_mul (dvd_refl _) h₁)) (hm a ha)).trans
      (by apply dvd_of_eq;ring)

end Steps.Factors
