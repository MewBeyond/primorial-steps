import Steps.BoxEval

/-! The columns are low powers of the first coordinate and the same powers weighted by the second. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

def entry (u y : ℤ) (i : ℕ) := if i < 4 then u^i else y*u^(i-4)

def table {ι : Type} (u y : ι → ℤ) {n : ℕ} (a : Fin n → ι) :
    Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => entry (u (a i)) (y (a i)) j.val

def terms (p q : ℕ → ℤ) (i : ℕ) := if i < 4 then p i else q (i-4)

variable {ι : Type} {u y : ι → ℤ} {n : ℕ}

lemma entry_sum (p q : ℕ → ℤ) (x t : ℤ) (j : ℕ) :
    ∑ i : Fin (4+j), entry x t i.val * terms p q i.val =
      valAt 4 p x + t*valAt j q x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => entry x t i * terms p q i),
    sum_range_add,valAt,valAt,mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_congr rfl fun i hi => by rw [entry,if_pos (mem_range.mp hi),terms,if_pos (mem_range.mp hi)]
  · exact sum_congr rfl fun i _ => by simp [entry,terms,not_lt_of_ge (Nat.le_add_right 4 i),mul_assoc]

lemma table_value (u y : ι → ℤ) (p q : ℕ → ℤ) {j : ℕ} (a : Fin (4+j) → ι) (i : Fin (4+j)) :
    (table u y a *ᵥ fun k => terms p q k.val) i =
      valAt 4 p (u (a i)) + y (a i)*valAt j q (u (a i)) :=
  entry_sum _ _ _ _ _

lemma table_four (u y : ι → ℤ) (a : Fin 4 → ι) :
    table u y a = Matrix.vandermonde (u ∘ a) := by
  ext i j
  exact if_pos j.isLt


end

end Steps.Box
