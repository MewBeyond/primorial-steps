import Steps.CurveFunction
import Steps.CurveRelation

/-! The recovered coefficients give a polynomial in the second variable with an identified leading term. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {M : ℤ} {g : ℕ → ℤ → ℤ}
  {x t z v c p : ℤ} {n j e i k : ℕ}

variable {F : Frame}

def block (r : ℕ) (a : ℕ → ℤ) (j : ℕ) (x : ℤ) :=
  valAt (width r j) (fun i => a (offset r j+i)) x

lemma val_poly (n : ℕ) (f : ℕ → ℤ) : IntegralPoly (valAt n f) := by
  induction n with
  | zero => exact ⟨0,fun x => by simp [val_zero]⟩
  | succ n ih =>
    have he : valAt (n+1) f = fun x => valAt n f x + x^n*f n := funext (val_succ n f)
    rw [he]
    exact ih.add ((identity_poly.pow n).mul (constant_poly _))

lemma block_family (r s : ℕ) (a : ℕ → ℤ) : Family s (block r a) :=
  fun _ _ => val_poly _ _

lemma block_sum (r : ℕ) (a : ℕ → ℤ) (x t : ℤ) (j : ℕ) :
    ∑ i ∈ range (width r j), mon x t r (offset r j+i)*a (offset r j+i) =
      t^j*block r a j x := by
  rw [block,valAt,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hv,hu⟩ := lookup (mem_range.mp hi)
  rw [mon,hv,hu]
  ring

lemma from_blocks {a : ℕ → ℤ} (ha : ∀ l > k, a l = 0) (hk : k < F.size)
    (he : ∑ l ∈ range F.size, mon x t F.r l*a l = 0) :
    form (vdeg F.r k) (block F.r a) x t = 0 := by
  have hv := v_bound (r:=F.r) (j:=F.s+1) (k:=k) hk
  have hs : range (offset F.r (vdeg F.r k + 1)) ⊆ range F.size :=
    range_subset_range.mpr ((offset_strict F.r).monotone (show vdeg F.r k+1 ≤ F.s+1 by omega))
  have ht := (layer F.r k).2
  rw [← sum_subset hs (fun l _ hl => by
    simp only [mem_range] at hl
    rw [ha l (by omega),mul_zero]),by_block] at he
  simp only [block_sum] at he
  exact he

lemma leading_block {a : ℕ → ℤ} (ha : ∀ l > k, a l = 0) (x : ℤ) :
    block F.r a (vdeg F.r k) x =
      valAt (udeg F.r k+1) (fun i => a (offset F.r (vdeg F.r k)+i)) x := by
  unfold block valAt
  symm
  refine sum_subset (range_subset_range.mpr (u_bound F.r k)) fun i _ hi => ?_
  have ht := decompose F.r k
  simp only [mem_range] at hi
  dsimp only
  rw [ha _ (by omega),mul_zero]


end

end Steps.Curve
