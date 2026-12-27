import Steps.ShortBranch

/-! A separable modulus can be lifted all at once via a derivative test. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing
open Steps.Coeffs
open UniqueFactorizationMonoid

lemma repeated_modulus {F V : ℚ[X]} (h₀ : F ≠ 0) (hf : F.Separable)
    (n : ℕ) (h : F ∣ V) (hd : F^n ∣ derivative V) : F^(n+1) ∣ V := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨Z,hz⟩ := ih ((pow_dvd_pow F (by omega : n ≤ n+1)).trans hd)
    have he : derivative V = F^n*(C ((n:ℚ)+1)*derivative F*Z+F*derivative Z) := by
      rw [hz,derivative_mul,derivative_pow_succ,pow_succ]
      ring
    rw [he,pow_succ] at hd
    have hp := (mul_dvd_mul_iff_left (pow_ne_zero n h₀)).mp hd
    have hq := (dvd_add_left (dvd_mul_right F (derivative Z))).mp hp
    have hu : IsCoprime F (C ((n:ℚ)+1)*derivative F) :=
      (unit_constant F (by positivity : (n:ℚ)+1 ≠ 0)).symm.mul_right
        ((separable_def _).mp hf)
    obtain ⟨T,ht⟩ := hu.dvd_of_dvd_mul_left hq
    rw [hz,ht,pow_succ _ (n+1),← mul_assoc]
    exact dvd_mul_right ..

lemma derivative_lift {F H : ℚ[X]} {k : ℕ} (hk : 0 < k)
    (h₀ : F ≠ 0) (hf : F.Separable) (h : F ∣ H-X)
    (hd : F^(k-1) ∣ derivative H) : F^k ∣ F.comp H := by
  have h₁ : F ∣ F.comp H := by
    obtain ⟨T,ht⟩ := h
    rw [show H = X+F*T by rw [← ht];ring]
    exact shift_preserves (P := F) (A := X) (Q := F) (by rw [comp_X]) T
  have h₂ : F^(k-1) ∣ derivative (F.comp H) := by
    rw [derivative_comp]
    exact dvd_mul_of_dvd_left hd _
  simpa only [Nat.sub_add_cancel hk] using repeated_modulus h₀ hf (k-1) h₁ h₂

lemma pull_power {A Y F H : ℚ[X]} {k : ℕ} (hk : 0 < k)
    (h₀ : F ≠ 0) (hf : F.Separable) (h : F ∣ H-X) (hd : F^(k-1) ∣ derivative H)
    (hm : 2 ≤ F.natDegree) (hu : 3 ≤ H.natDegree)
    (hv : A^k*F ∣ Y*(Y+1)) :
    ∃ W : ℚ[X], W.Separable ∧ 2 ≤ W.natDegree ∧
      W.natDegree ≤ F.natDegree*H.natDegree-k*F.natDegree ∧
      (A.comp H*F)^k*W ∣ Y.comp H*(Y.comp H+1) := by
  obtain ⟨G,hg⟩ := derivative_lift hk h₀ hf h hd
  obtain ⟨h₁,h₂⟩ := residue_degree hk hf hm hu hg
  refine ⟨radical G,PerfectField.separable_iff_squarefree.mpr squarefree_radical,h₁,h₂,?_⟩
  have he := map_dvd (compRingHom H) hv
  change (A^k*F).comp H ∣ (Y*(Y+1)).comp H at he
  rw [mul_comp,pow_comp,hg,mul_comp,add_comp,one_comp,← mul_assoc] at he
  rw [mul_pow]
  exact (mul_dvd_mul (dvd_refl _) radical_dvd_self).trans he

end Steps.Tree
