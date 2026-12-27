import Steps.BoxVander

/-! Exact exponents of the side lengths in the two archimedean determinant bounds. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {U V : ℤ} {n : ℕ}

def volume (n : ℕ) (U V : ℤ) := (n.factorial:ℤ)*∏ j : Fin n, entry U V j.val

lemma bound (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ V)
    {w : Fin n → ι} (hw : ∀ i, w i ∈ S) :
    |(table u y w).det| ≤ volume n U V := by
  refine det_columns _ _ (fun i j => ?_)
  change |entry _ _ _| ≤ _
  simp only [entry]
  split_ifs
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx _ (hw i)) _
  rw [abs_mul,abs_pow]
  exact mul_le_mul (hy _ (hw i)) (pow_le_pow_left₀ (abs_nonneg _) (hx _ (hw i)) _)
    (by positivity) ((abs_nonneg _).trans (hy _ (hw i)))

lemma volumeEight (U V : ℤ) : volume 8 U V = (Nat.factorial 8:ℤ)*U^12*V^4 := by
  norm_num [volume,entry,Fin.prod_univ_succ]
  ring

lemma volumeTen (U V : ℤ) : volume 10 U V = (Nat.factorial 10:ℤ)*U^21*V^6 := by
  norm_num [volume,entry,Fin.prod_univ_succ]
  ring


end

end Steps.Box
