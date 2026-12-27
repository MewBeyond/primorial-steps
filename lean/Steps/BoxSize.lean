import Steps.BoxMinor

/-! Entrywise bounds on cofactor certificates, uniform in the number of sample points. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {M : ℤ} {n : ℕ}

def Fits (S : Finset ι) (u y : ι → ℤ) (M : ℤ) :=
  10 ≤ M ∧ ∀ i ∈ S, |u i| ≤ M ∧ |y i| ≤ M

lemma entry_size (hm : 10 ≤ M) {x t : ℤ} (hx : |x| ≤ M) (ht : |t| ≤ M)
    {i : ℕ} (hi : i < 10) : |entry x t i| ≤ M^6 := by
  have hm' : 1 ≤ M := by omega
  rw [entry]
  split_ifs with h
  · rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans (pow_le_pow_right₀ hm' (by omega))
  rw [abs_mul,abs_pow]
  refine (mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)
    (by omega)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hm' (by omega)

lemma cofactor_size (h : Fits S u y M) (hn : n ≤ 9) {a : Fin (n+1) → ι}
    (ha : ∀ i, a i ∈ S) (i j : Fin (n+1)) :
    |(table u y a).adjugate i j| ≤ M^70 := by
  rw [adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have hm : 1 ≤ M := by linarith [h.1]
  refine (det_uniform (B:=M^6) ?_).trans ?_
  · intro k l
    have hv := h.2 _ (ha (j.succAbove k))
    exact entry_size h.1 hv.1 hv.2 (by omega)
  have hb : (n.factorial:ℤ) ≤ M^9 := by
    have hs : (n.factorial:ℤ) ≤ (Nat.factorial 9:ℤ) := by
      exact_mod_cast Nat.factorial_le hn
    exact hs.trans ((show (Nat.factorial 9:ℤ) ≤ 10^9 by norm_num [Nat.factorial]).trans
      (pow_le_pow_left₀ (by norm_num) h.1 9))
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ hm (by omega)


end

end Steps.Box
