import Steps.CurveDenominator
import Steps.CurveThin

/-! Three ordinates give both the denominator bound and the small leading coefficient. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
def tripleGap (x y z : ℤ) := (x-y)*(x-z)*(y-z)
def tripleSum (x y z t v w : ℤ) := t*(y-z)-v*(x-z)+w*(x-y)
def residual (Z A C x t : ℤ) := Z*t+A*x+C

variable {x y z t v w D Z A C : ℤ} {p : ℕ → ℤ} {J Q : ℕ}

lemma sum_from_graph (hp : p 3 = 0) (hx : valAt 4 p x + t*D = 0)
    (hy : valAt 4 p y + v*D = 0) (hz : valAt 4 p z + w*D = 0) :
    tripleGap x y z*(-p 2) = D*tripleSum x y z t v w := by
  norm_num [valAt,sum_range_succ,hp] at hx hy hz
  unfold tripleGap tripleSum
  linear_combination -(y-z)*hx + (x-z)*hy - (x-y)*hz

lemma vanish_linear (x y z t v w Z A C : ℤ) :
    tripleSum x y z (residual Z A C x t) (residual Z A C y v) (residual Z A C z w) =
      Z*tripleSum x y z t v w := by
  unfold tripleSum residual
  ring

lemma triple_bound (hx : t.natAbs ≤ J) (hy : v.natAbs ≤ J) (hz : w.natAbs ≤ J)
    (h₁ : Q ≤ (x-y).natAbs) (h₂ : Q ≤ (x-z).natAbs) (h₃ : Q ≤ (y-z).natAbs) :
    (tripleSum x y z t v w).natAbs*Q^2 ≤ 3*J*(tripleGap x y z).natAbs := by
  have hu : (tripleSum x y z t v w).natAbs ≤
      t.natAbs*(y-z).natAbs+v.natAbs*(x-z).natAbs+w.natAbs*(x-y).natAbs := by
    unfold tripleSum
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (Int.natAbs_mul _ _).le)
    rw [sub_eq_add_neg]
    simpa only [Int.natAbs_neg,Int.natAbs_mul] using Int.natAbs_add_le (t*(y-z)) (-(v*(x-z)))
  calc
    _ ≤ (t.natAbs*(y-z).natAbs+v.natAbs*(x-z).natAbs+w.natAbs*(x-y).natAbs)*Q^2 :=
      Nat.mul_le_mul_right _ hu
    _ = t.natAbs*(y-z).natAbs*(Q*Q)+v.natAbs*(x-z).natAbs*(Q*Q)+w.natAbs*(x-y).natAbs*(Q*Q) :=
      by ring
    _ ≤ J*(y-z).natAbs*((x-y).natAbs*(x-z).natAbs)+J*(x-z).natAbs*((x-y).natAbs*(y-z).natAbs)+
        J*(x-y).natAbs*((x-z).natAbs*(y-z).natAbs) := Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul h₁ h₂))
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hy) (Nat.mul_le_mul h₁ h₃)))
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ hz) (Nat.mul_le_mul h₂ h₃))
    _ = _ := by simp only [tripleGap,Int.natAbs_mul];ring

lemma coefficient_bound {c : ℤ} (h : tripleGap x y z*c = D*tripleSum x y z t v w)
    (hZ : tripleGap x y z ≠ 0)
    (hx : (residual Z A C x t).natAbs ≤ J) (hy : (residual Z A C y v).natAbs ≤ J)
    (hz : (residual Z A C z w).natAbs ≤ J) (h₁ : Q ≤ (x-y).natAbs)
    (h₂ : Q ≤ (x-z).natAbs) (h₃ : Q ≤ (y-z).natAbs) :
    c.natAbs*Z.natAbs*Q^2 ≤ D.natAbs*(3*J) := by
  have he := triple_bound hx hy hz h₁ h₂ h₃
  rw [vanish_linear,Int.natAbs_mul] at he
  have hv := congrArg Int.natAbs h
  rw [Int.natAbs_mul,Int.natAbs_mul] at hv
  apply Nat.le_of_mul_le_mul_right _ (Int.natAbs_pos.mpr hZ)
  calc
    _ = (tripleGap x y z).natAbs*c.natAbs*Z.natAbs*Q^2 := by ring
    _ = D.natAbs*(Z.natAbs*(tripleSum x y z t v w).natAbs*Q^2) := by rw [hv];ring
    _ ≤ _ := by rw [mul_assoc D.natAbs];exact Nat.mul_le_mul_left _ he

end

end Steps.Curve
