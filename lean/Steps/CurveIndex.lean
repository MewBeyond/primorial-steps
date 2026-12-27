import Steps.BoxDet

/-! Consecutive blocks of monomials with degrees growing by two. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {j i k d n l r : ℕ}

def offset (r j : ℕ) := (r+j)*j

def width (r j : ℕ) := r+2*j+1

lemma block_end (r j : ℕ) : offset r (j+1) = offset r j + width r j := by
  unfold offset width
  ring

lemma offset_strict (r : ℕ) : StrictMono (offset r) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [block_end]
  unfold width
  omega

lemma layer_exists (r k : ℕ) : ∃ j, offset r j ≤ k ∧ k < offset r (j+1) := by
  induction k with
  | zero => exact ⟨0,by simp [offset],by simp [offset]⟩
  | succ k ih =>
    obtain ⟨j,h₁,h₂⟩ := ih
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt h₂) with h|h
    · exact ⟨j,by omega,h⟩
    exact ⟨j+1,h.ge,h.trans_lt (offset_strict r (by omega))⟩

def vdeg (r k : ℕ) := (layer_exists r k).choose
def udeg (r k : ℕ) := k - offset r (vdeg r k)
def depth (r k : ℕ) := min (vdeg r k) (udeg r k/2)

lemma layer (r k : ℕ) : offset r (vdeg r k) ≤ k ∧ k < offset r (vdeg r k+1) :=
  (layer_exists r k).choose_spec

lemma decompose (r k : ℕ) : offset r (vdeg r k)+udeg r k = k :=
  Nat.add_sub_of_le (layer r k).1

lemma u_bound (r k : ℕ) : udeg r k < width r (vdeg r k) := by
  have h := (layer r k).2
  rw [block_end] at h
  have := decompose r k
  omega

lemma v_bound (h : k < offset r j) : vdeg r k < j := by
  exact (offset_strict r).lt_iff_lt.mp ((layer r k).1.trans_lt h)

lemma lookup (h : i < width r j) :
    vdeg r (offset r j+i) = j ∧ udeg r (offset r j+i) = i := by
  have ht : offset r j+i < offset r (j+1) := by rw [block_end];omega
  have hu := (offset_strict r).lt_iff_lt.mp
    ((Nat.le_add_right (offset r j) i).trans_lt (layer r _).2)
  have hv := v_bound ht
  have he : vdeg r (offset r j+i) = j := by omega
  exact ⟨he,by simp [udeg,he]⟩

lemma degrees {s : ℕ} (h : k < offset r (s+1)) :
    vdeg r k ≤ s ∧ udeg r k ≤ r+2*s := by
  have hu := u_bound r k
  have hv := v_bound h
  unfold width at hu
  omega


end

end Steps.Curve
