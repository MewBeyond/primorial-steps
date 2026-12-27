import Steps.BoxResidues
import Steps.BoxNat

/-! A line intersects the progression congruence at few abscissae even with a nonunit slope denominator. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma affine_count {D A C : ℤ} (hd : D ≠ 0) (hc : a.Coprime b) (hb : 0 < b)
    (hu : Set.InjOn x (S : Set ℕ))
    (he : ∀ i ∈ S, a+i*b = t i*x i^2)
    (h : ∀ i ∈ S, D*t i = A+C*x i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, ((x i:ℤ)-x j).natAbs^3 < b) :
    S.card ≤ 3^b.primeFactors.card := by
  let f (k : ℕ) := if k = 0 then -D*a else if k = 2 then A else if k = 3 then C else 0
  have hf (z : ℤ) : valAt 4 f z = z^2*(A+C*z)-D*a := by
    norm_num [valAt,sum_range_succ,f]
    ring
  have h₀ : valAt 4 f 0 = -D*a := by rw [hf]; ring
  have hi : IsCoprime (b:ℤ) (a:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.symm)
  refine local_count (u:=fun i => (x i:ℤ)) (n:=3) (by decide) hb hi hd h₀ ?_
    (fun i hi j hj hij => hu hi hj (by dsimp at hij;exact_mod_cast hij)) hg
  intro i hi
  have hv : (a:ℤ)+i*b = (t i:ℤ)*x i^2 := by exact_mod_cast he i hi
  rw [hf,← h _ hi]
  refine ⟨(i:ℤ),?_⟩
  linear_combination -D*hv

lemma line_equation {x y z u v w p q : ℕ} (hy : y=x+p) (hz : z=y+q)
    (hl : q*u+p*w = (p+q)*v) :
    ((z:ℤ)-x)*v = (z:ℤ)*u-x*w+((w:ℤ)-u)*y := by
  have he : (q:ℤ)*u+p*w = ((p:ℤ)+q)*v := by exact_mod_cast hl
  subst z y
  push_cast
  linear_combination -he


end

end Steps.Box
