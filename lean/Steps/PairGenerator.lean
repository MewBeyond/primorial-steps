import Steps.ReducePair
import Steps.SchurBlock

/-! One auxiliary polynomial and one finite exclusion. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid

theorem pair_generator {F : ℤ[X]} (hd : 2 ≤ F.natDegree) (hf : Reduced F) :
    ∃ T : ℤ[X], 0 < T.natDegree ∧ ∃ L : ℤ, L ≠ 0 ∧
      ∀ p : ℕ, p.Prime → IsCoprime L (p:ℤ) → ∀ z : ℤ, (p:ℤ) ∣ T.eval z → Split F p := by
  obtain ⟨R,hR,hb⟩ := constant_bezout hf
  obtain ⟨H,U,V,W,hh,⟨A,hA⟩,⟨B,hB⟩,⟨D,hD⟩⟩ := branches hd hf
  obtain ⟨d,hd',T,ht,hg⟩ := generator_equation hh
  obtain ⟨d₁,h₁,g₁⟩ := good_specialization U
  obtain ⟨d₂,h₂,g₂⟩ := good_specialization V
  obtain ⟨d₃,h₃,g₃⟩ := good_specialization W
  obtain ⟨d₄,h₄,g₄⟩ := good_specialization A
  obtain ⟨d₅,h₅,g₅⟩ := good_specialization B
  obtain ⟨d₆,h₆,g₆⟩ := good_specialization D
  refine ⟨T,ht,R*(d*(d₁*(d₂*(d₃*(d₄*(d₅*d₆)))))),by positivity,fun p hp he z hz => ?_⟩
  simp only [IsCoprime.mul_left_iff] at he
  obtain ⟨hR',h',e₁,e₂,e₃,e₄,e₅,e₆⟩ := he
  obtain ⟨u,hu⟩ := g₁ z p hp.pos e₁
  obtain ⟨v,hv⟩ := g₂ z p hp.pos e₂
  obtain ⟨w,hw⟩ := g₃ z p hp.pos e₃
  obtain ⟨a,ha⟩ := g₄ z p hp.pos e₄
  obtain ⟨b,hb'⟩ := g₅ z p hp.pos e₅
  obtain ⟨c,hc⟩ := g₆ z p hp.pos e₆
  refine two_simple hp hb hR' hu hv hw (hg z p h' hz) ha hb' hc ?_ ?_ ?_
  · rw [← eval_comp,hA,eval_mul]
  · rw [← eval_comp,hB,eval_mul]
  simpa only [eval_sub,eval_mul,eval_one] using congrArg (fun P : ℚ[X] => P.eval (z:ℚ)) hD

end Steps.Factors
