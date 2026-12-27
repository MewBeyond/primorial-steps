import Steps.Cyclic

/-! Rotation in the trace-zero plane, expressed in the affine chart
    of a homogeneous polynomial of degree d. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical
open Polynomial

noncomputable section

def radius (b : ℤ) : ℤ[X] := X^2+X*C b+(C b)^2
def delta (b : ℤ) (d f : ℤ[X]) : ℤ[X] :=
  2*radius b*derivative f-d*(2*X+C b)*f

def E (b : ℤ) : ℤ[X] := tri X (C b) (-(X+C b))
def V (b : ℤ) : ℤ[X] := disc X (C b) (-(X+C b))
def Z (b : ℤ) (n : ℕ) : ℤ[X] := cyc X (C b) (-(X+C b)) n

lemma delta_add (b : ℤ) (d f g : ℤ[X]) :
    delta b d (f+g) = delta b d f + delta b d g := by
  unfold delta
  rw [derivative_add]
  ring

lemma delta_mul (b : ℤ) (d e f g : ℤ[X]) :
    delta b (d+e) (f*g) = f*delta b e g + g*delta b d f := by
  unfold delta
  rw [derivative_mul]
  ring

lemma delta_const {c : ℤ[X]} (hc : derivative c=0) (b : ℤ) (d f : ℤ[X]) :
    delta b d (c*f) = c*delta b d f := by
  unfold delta
  rw [derivative_mul,hc]
  ring

lemma delta_E (b : ℤ) : delta b 3 (E b) = -C b*V b := by
  unfold E V delta radius tri disc
  simp only [derivative_neg,derivative_add,derivative_mul,derivative_X,derivative_C]
  ring

lemma delta_V (b : ℤ) : delta b 3 (V b) = 27*C b*E b := by
  unfold E V delta radius tri disc
  simp only [derivative_neg,derivative_add,derivative_mul,derivative_sub,derivative_X,derivative_C]
  ring

lemma flow_recur (b : ℤ) (n : ℕ) :
    Z b (n+2) = -(2*(n+1:ℤ[X])+1)*(V b*Z b (n+1)) +
      (gain (n+1) : ℤ[X])*(E b*(E b*Z b n)) := by
  unfold Z E V
  simp only [cyc]
  ring

lemma flow_base (b : ℤ) :
    delta b 4 (Z b 1) = -(gain 1:ℤ[X])*C b*E b*Z b 0 ∧
      E b*delta b 1 (Z b 0) = -C b*(Z b 1+V b*Z b 0) := by
  unfold delta Z E V radius tri disc
  rw [show gain 1=24 by decide]
  simp only [cyc,derivative_mul,derivative_sub,derivative_add,derivative_neg,
    derivative_X,derivative_C,derivative_X_pow,derivative_ofNat]
  norm_num
  constructor <;> ring

end

end Steps.Spacing.Mark
