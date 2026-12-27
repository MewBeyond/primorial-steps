import Steps.CurveRoom

/-! Translate t one layer at a time whenever the preceding block contains the same power of u. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

open Matrix

variable {j i k d n l r : ℕ}

def centeredTerm (x t T : ℤ) (r d k : ℕ) :=
  let e := min d (room r k)
  x^udeg r k*(t-T)^e*t^(vdeg r k-e)

lemma center_step (x t T : ℤ) (h : d < room r k) :
    centeredTerm x t T r (d+1) k = centeredTerm x t T r d k +
      centeredTerm x t T r d (earlier r k)*(-T) := by
  obtain ⟨_,hu,hv,hd⟩ := room_step h
  have he : vdeg r k - d = vdeg r (earlier r k)-d+1 := by
    have := room_le r (earlier r k)
    omega
  simp only [centeredTerm,min_eq_left h.le,min_eq_left (show d+1 ≤ room r k from h),
    min_eq_left hd,hu,he,show vdeg r k-(d+1) = vdeg r (earlier r k)-d by omega]
  ring

def shear (r d : ℕ) (T : ℤ) (i k : ℕ) :=
  (if i=k then (1:ℤ) else 0) +
    (if d < room r k then if i=earlier r k then -T else 0 else 0)

def shears (r d n : ℕ) (T : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => shear r d T i.val k.val

lemma det_shears (r d n : ℕ) (T : ℤ) : (shears r d n T).det = 1 := by
  have ht : (shears r d n T).BlockTriangular id := by
    intro i k h
    change k.val < i.val at h
    by_cases hd : d < room r k.val
    · have he := (room_step hd).1
      simp [shears,shear,hd,show i.val ≠ k.val by omega,show i.val ≠ earlier r k.val by omega]
    simp [shears,shear,hd,show i.val ≠ k.val by omega]
  rw [det_of_upperTriangular ht]
  refine prod_eq_one fun i _ => ?_
  simp only [shears,of_apply,shear,ite_true]
  split_ifs with h₁ h₂
  · have := (room_step h₁).1
    omega
  all_goals simp

lemma shear_sum (r d : ℕ) (x t T : ℤ) (hk : k < n) :
    ∑ i ∈ range n, centeredTerm x t T r d i * shear r d T i k =
      centeredTerm x t T r (d+1) k := by
  by_cases hd : d < room r k
  · have he := (room_step hd).1.trans hk
    rw [center_step x t T hd]
    simp [shear,hd,mul_add,sum_add_distrib,mul_ite,hk,he]
  have he : min (d+1) (room r k) = min d (room r k) := by omega
  simp [shear,hd,mul_ite,hk,centeredTerm,he]


end

end Steps.Curve
