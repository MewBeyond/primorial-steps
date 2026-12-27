import Steps.LogGain

/-! The real form of the gain. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial
open Filter

lemma Span.enlarge {n B A x u v : ℕ} (h : Span n B x) (hb : 0 < B)
    (hn : 2*(A+1) ≤ n) (hu : 2^n*u ≤ A*v) :
    gain (Real.log 2/(2*B)) x*(u:ℝ) ≤ v := by
  have ha := h.absorb (by omega) hb hn
  have hv : (2:ℝ)^n*u ≤ ↑(A+1:ℕ)*(v:ℝ) := by
    exact_mod_cast hu.trans (Nat.mul_le_mul_right v (by omega : A ≤ A+1))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(A+1:ℕ) by positivity)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans hv

theorem Values.enhanced {F : ℤ[X]} {k : ℕ} {cond : ℕ → Prop} (h : Values F k cond) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℕ, ∃ x D : ℕ, T < x ∧ cond x ∧
      F.eval (x:ℤ) ≠ 0 ∧ Root F (D^k) x ∧ gain c x*x ≤ (D:ℝ)^k := by
  obtain ⟨B,A,hb,h⟩ := h
  refine ⟨Real.log 2/(2*B),div_pos (Real.log_pos (by norm_num)) (by positivity),fun T => ?_⟩
  obtain ⟨n,⟨x,D,hx,hc,hf,hd,hg⟩,hn⟩ :=
    (h.and (eventually_ge_atTop (T+2*(A+1)))).exists
  exact ⟨x,D,(show T ≤ n by omega).trans_lt hx.big,hc,hf,hd,by
    simpa only [Nat.cast_pow] using hx.enlarge hb (by omega) hg⟩

theorem enhanced_values {F : ℤ[X]} {k m : ℕ} (a : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (hd : 2 ≤ F.natDegree) (hf : Reduced F) (hp : PrimeInput F) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℕ, ∃ x D : ℕ, T < x ∧ x ≡ a [MOD m] ∧
      F.eval (x:ℤ) ≠ 0 ∧ Root F (D^k) x ∧ gain c x*x ≤ (D:ℝ)^k :=
  (large_values a hk hm hd hf hp).enhanced

end Steps.Grid
