import Steps.IntegralRemainder

/-! Transfer to another family of integer values with a prescribed growth exponent. -/

namespace Steps.Lifting

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors

def absolute (F : ℤ[X]) (x : ℕ) : ℕ := (F.eval (x:ℤ)).natAbs

def Stream (k u v : ℕ) (F : ℕ → ℕ) (cond : ℕ → Prop) : Prop :=
  ∃ B C : ℕ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ x D : ℕ,
    Span n B x ∧ cond x ∧ F x ≠ 0 ∧ D^k ∣ F x ∧ 2^n*x^u ≤ C*(D^k)^v

def Move (k J A : ℕ) (F G : ℕ → ℕ) (outCond inCond : ℕ → Prop) : Prop :=
  ∃ B C M : ℕ, 0 < M ∧ ∀ᶠ t : ℕ in atTop, inCond t → ∃ x R : ℕ,
    outCond x ∧ F x ≠ 0 ∧ t ≤ x ∧ x ≤ B*t^J ∧ t^A ≤ C*R^k ∧ R^k*G t ∣ M*F x

lemma stream_base {F : ℤ[X]} {k m : ℕ} (a : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (hd : 2 ≤ F.natDegree) (hf : Reduced F) :
    Stream k 1 1 (absolute F) (fun x => x ≡ a [MOD m]) := by
  simpa only [Stream,absolute,pow_one,Int.natAbs_ne_zero,Root,Values]
    using value_stream a hk hm hd hf

lemma Stream.enhance {k u v : ℕ} {F : ℕ → ℕ} {cond : ℕ → Prop} (h : Stream k u v F cond) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℕ, ∃ x D : ℕ, T < x ∧ cond x ∧
      F x ≠ 0 ∧ D^k ∣ F x ∧ Grid.gain c x*(x:ℝ)^u ≤ ((D:ℝ)^k)^v := by
  obtain ⟨B,A,hb,h⟩ := h
  refine ⟨Real.log 2/(2*B),div_pos (Real.log_pos (by norm_num)) (by positivity),fun T => ?_⟩
  obtain ⟨n,⟨x,D,hx,hc,hf,hd,hg⟩,hn⟩ :=
    (h.and (eventually_ge_atTop (T+2*(A+1)))).exists
  exact ⟨x,D,(show T ≤ n by omega).trans_lt hx.big,hc,hf,hd,by
    simpa only [Nat.cast_pow] using hx.enlarge hb (by omega) hg⟩

lemma mark_cost {n t a b A R D k C H : ℕ}
    (h₁ : 2^n*t^a ≤ H*(D^k)^b) (h₂ : t^A ≤ C*R^k) :
    2^n*t^(a+A*b) ≤ H*C^b*((R*D)^k)^b := by
  rw [pow_add,pow_mul,← mul_assoc]
  refine (Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₂ b)).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow]
  ring

end Steps.Lifting
