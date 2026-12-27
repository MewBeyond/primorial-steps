import Steps.TransferCost

/-! From exact rational identities to natural-number divisibility. -/

namespace Steps.Lifting

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors

lemma ev (F : ℤ[X]) (x : ℕ) :
    (overQ F).eval (x:ℚ) = ((F.eval (x:ℤ):ℤ):ℚ) := by
  simpa only [Int.cast_natCast] using specialise F (x:ℤ)

lemma value_identity {F W : ℤ[X]} {Y G : ℚ[X]} {k D t y : ℕ}
    (hg : (overQ F).comp Y = (overQ F)^k*G)
    (hy : Y.eval (t:ℚ) = y)
    (h : ∀ x : ℤ, ∃ b : ℤ, (D:ℚ)*G.eval (x:ℚ) = ((W.eval x:ℤ):ℚ)*b) :
    absolute F t ^ k * absolute W t ∣ D*absolute F y := by
  obtain ⟨b,hb⟩ := h t
  rw [Int.cast_natCast] at hb
  have hv := congrArg (fun P : ℚ[X] => P.eval (t:ℚ)) hg
  dsimp only at hv
  rw [eval_comp,hy,eval_mul,eval_pow,ev,ev] at hv
  have he : (D:ℤ)*F.eval (y:ℤ) = (F.eval (t:ℤ))^k*W.eval (t:ℤ)*b := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hv,mul_left_comm,hb]
    ring
  have ht := congrArg Int.natAbs he
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  exact ⟨b.natAbs,ht⟩

lemma to_move {F W : ℤ[X]} {Y G : ℚ[X]} {k D m M a c B : ℕ}
    (hf : F ≠ 0) (hd : 0 < D)
    (hg : (overQ F).comp Y = (overQ F)^k*G)
    (h : ∀ x : ℤ, ∃ b : ℤ, (D:ℚ)*G.eval (x:ℚ) = ((W.eval x:ℤ):ℚ)*b)
    (ht : ∀ᶠ x : ℕ in atTop, x ≡ c [MOD M] →
      ∃ y : ℕ, y ≡ a [MOD m] ∧ Y.eval (x:ℚ) = y ∧ x ≤ y ∧ y ≤ B*x^Y.natDegree) :
    Move k Y.natDegree (k*F.natDegree) (absolute F) (absolute W)
      (fun y => y ≡ a [MOD m]) (fun x => x ≡ c [MOD M]) := by
  obtain ⟨A,_,hs⟩ := absolute_height F hf
  obtain ⟨s,hp⟩ := sign_stable F hf
  obtain ⟨q,hq⟩ := eventually_atTop.1 hp
  refine ⟨B,A^k,D,hd,?_⟩
  filter_upwards [ht,hs,eventually_ge_atTop q] with x hx hv hh he
  obtain ⟨y,hy,hy',hl,hu⟩ := hx he
  have hn := hq y (hh.trans hl)
  refine ⟨y,absolute F x,hy,Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul (by omega :
    s*F.eval (y:ℤ) ≠ 0)),hl,hu,?_,value_identity hg hy' h⟩
  rw [mul_comm k,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left hv.1 _

end Steps.Lifting
