import Steps.CurveSlots
import Steps.CurveDifferences

/-! A sequence of integral upper triangular operations installs the affine correction. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Matrix

variable {j i k d n l r : ℕ}

def skewTerm (x t T Z A C : ℤ) (r d k : ℕ) :=
  let e := min d (slots r k)
  x^udeg r k*(residual Z A C x (t-T))^e*(t-T)^(room r k-e)*t^(vdeg r k-room r k)

lemma skew_step (x t T Z A C : ℤ) (h : d < slots r k) :
    skewTerm x t T Z A C r (d+1) k = skewTerm x t T Z A C r d k*Z +
      skewTerm x t T Z A C r d (earlier r k)*C +
      skewTerm x t T Z A C r d (earlier r k+1)*A := by
  have h₀ := slots_step h (i:=0) (by decide)
  simp only [Nat.add_zero] at h₀
  obtain ⟨_,hu,hv,hd⟩ := h₀
  obtain ⟨_,hu',hv',hd'⟩ := slots_step h (i:=1) le_rfl
  have he : vdeg r k - d = vdeg r (earlier r k)-d+1 := by
    have := slots_le r (earlier r k)
    omega
  have hr : udeg r k+1 ≤ r := by unfold slots at h;omega
  have hr₀ := room_all (show udeg r k ≤ r by omega)
  have hr₁ := room_all (show udeg r (earlier r k) ≤ r by omega)
  have hr₂ := room_all (show udeg r (earlier r k+1) ≤ r by omega)
  simp only [skewTerm,hr₀,hr₁,hr₂,Nat.sub_self,pow_zero,mul_one,min_eq_left h.le,min_eq_left (show d+1 ≤ slots r k from h),
    min_eq_left hd,min_eq_left hd',hu,hu',he,
    show vdeg r k-(d+1) = vdeg r (earlier r k)-d by omega,
    show vdeg r (earlier r k+1) = vdeg r (earlier r k) by omega]
  unfold residual
  ring

def skewOp (r d : ℕ) (Z A C : ℤ) (i k : ℕ) :=
  if d < slots r k then
    (if i=k then Z else 0)+(if i=earlier r k then C else 0)+
      (if i=earlier r k+1 then A else 0)
  else if i=k then 1 else 0

def skewMatrix (r d n : ℕ) (Z A C : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => skewOp r d Z A C i.val k.val

lemma det_skew_op (r d n : ℕ) (Z A C : ℤ) :
    (skewMatrix r d n Z A C).det =
      ∏ k : Fin n, (if d < slots r k.val then Z else 1) := by
  have ht : (skewMatrix r d n Z A C).BlockTriangular id := by
    intro i k h
    change k.val < i.val at h
    by_cases hd : d < slots r k.val
    · have he := (slots_step hd (i:=1) le_rfl).1
      simp [skewMatrix,skewOp,hd,show i.val ≠ k.val by omega,show i.val ≠ earlier r k.val by omega,
        show i.val ≠ earlier r k.val+1 by omega]
    simp [skewMatrix,skewOp,hd,show i.val ≠ k.val by omega]
  rw [det_of_upperTriangular ht]
  refine prod_congr rfl fun k _ => ?_
  by_cases hd : d < slots r k.val
  · have he := (slots_step hd (i:=1) le_rfl).1
    simp [skewMatrix,skewOp,hd,show k.val ≠ earlier r k.val by omega,
      show k.val ≠ earlier r k.val+1 by omega]
  simp [skewMatrix,skewOp,hd]

lemma skew_sum (r d : ℕ) (x t T Z A C : ℤ) (hk : k < n) :
    ∑ i ∈ range n, skewTerm x t T Z A C r d i * skewOp r d Z A C i k =
      skewTerm x t T Z A C r (d+1) k := by
  by_cases hd : d < slots r k
  · have he := (slots_step hd (i:=1) le_rfl).1.trans hk
    rw [skew_step x t T Z A C hd]
    simp [skewOp,hd,mul_add,sum_add_distrib,mul_ite,hk,he,show earlier r k < n by omega]
  have he : min (d+1) (slots r k) = min d (slots r k) := by omega
  simp [skewOp,hd,mul_ite,hk,skewTerm,he]

end

end Steps.Curve
