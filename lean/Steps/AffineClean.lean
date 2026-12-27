import Steps.AffineBase

/-! Removing all fixed bad primes by an affine change. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial
open Filter

def Affine (F f : ℤ[X]) (c M K : ℤ) : Prop :=
  f.eval 0 = 1 ∧ ∀ x : ℤ,
    F.eval (c+M*x) = F.eval c*f.eval x ∧
    (derivative f).eval x = K*(derivative F).eval (c+M*x) ∧
    IsCoprime K (f.eval x)

lemma normalize {F : ℤ[X]} {c M K : ℤ} (hc : F.eval c ≠ 0) (hm : M = F.eval c*K) :
    ∃ f : ℤ[X], Affine F f c M K := by
  let G := F.comp (C c+X)
  let T : ℤ[X] := C M * X
  let A := G.divX.comp T
  let f := 1+C K*X*A
  have he : G.coeff 0 = F.eval c := by simp [coeff_zero_eq_eval_zero,G,eval_comp]
  have hp : F.comp (C c+T) = C (F.eval c)*f := by
    have h₁ := congrArg (fun p : ℤ[X] => p.comp T) (X_mul_divX_add G)
    dsimp only at h₁
    rw [he,add_comp,mul_comp,X_comp,C_comp] at h₁
    have h₂ : G.comp T = F.comp (C c+T) := by unfold G;rw [comp_assoc,add_comp,C_comp,X_comp]
    rw [← h₂,← h₁]
    change T*A+C (eval c F) = C (eval c F)*(1+C K*X*A)
    rw [show T = C M * X from rfl,hm,map_mul]
    ring
  refine ⟨f,by simp [f],fun x => ⟨?_,?_,?_⟩⟩
  · have h := congrArg (fun p : ℤ[X] => p.eval x) hp
    simpa [eval_comp,T] using h
  · have h := congrArg (fun p : ℤ[X] => (derivative p).eval x) hp
    dsimp only at h
    rw [derivative_comp,derivative_C_mul] at h
    have h' : M*(derivative F).eval (c+M*x) = F.eval c*(derivative f).eval x := by
      simpa [T,derivative_C_mul,eval_comp] using h
    apply mul_left_cancel₀ hc
    rw [← h',hm,mul_assoc]
  refine ⟨-(x*A.eval x),1,?_⟩
  simp only [f,eval_add,eval_mul,eval_one,eval_X,eval_C]
  ring

end Steps.Grid
