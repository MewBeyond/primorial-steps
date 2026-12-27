import Steps.FiniteGain

/-! From polynomially bounded primes to the height scale. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial
open Filter

def Supply (f : ℤ[X]) (k : ℕ) : Prop :=
  ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∃ s : Finset ℕ, s.card = 6*n ∧
    ∀ p ∈ s, Split f p ∧ p ≤ n^A ∧ IsCoprime (k*(derivative f).eval 0) (p:ℤ)

def Span (n B x : ℕ) := 2^(6*n) ≤ x ∧ x ≤ n^(B*n)

lemma bounds {s : Finset ℕ} {n A : ℕ} {f : ℤ[X]} {k : ℕ} (h : s.card = 6*n)
    (hs : ∀ p ∈ s, Split f p ∧ p ≤ n^A ∧ IsCoprime (k*(derivative f).eval 0) (p:ℤ)) :
    Span n (A*6) (∏ p ∈ s,p) ∧
      IsCoprime (k*(derivative f).eval 0) ((∏ p ∈ s,p:ℕ):ℤ) := by
  refine ⟨⟨h ▸ prod_lower (s := s) (fun p hp => (hs p hp).1.1),?_⟩,?_⟩
  · have hb : (∏ p ∈ s,p) ≤ ∏ _p ∈ s,n^A :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2.1)
    rwa [prod_const,h,← pow_mul,← mul_assoc] at hb
  rw [Nat.cast_prod]
  exact IsCoprime.prod_right fun p hp => (hs p hp).2.2

lemma Span.big {n x B : ℕ} (h : Span n B x) : n < x :=
  (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 6*n))).trans_le h.1

lemma Span.sample {n q k x e R : ℕ} (h : Span n R q) (hn : 2 ≤ n) (hk : 0 < k)
    (hl : (q^k)^k ≤ x) (hu : x < (2*q^k)^(e*k+1)) :
    Span n ((1+R*k)*(e*k+1)) x := by
  refine ⟨h.1.trans ((Nat.le_pow hk).trans ((Nat.le_pow hk).trans hl)),hu.le.trans ?_⟩
  have ht := Nat.mul_le_mul (hn.trans (Nat.le_pow (by omega : 0 < n))) (Nat.pow_le_pow_left h.2 k)
  refine (Nat.pow_le_pow_left ht _).trans_eq ?_
  rw [← pow_mul,← pow_add,← pow_mul]
  congr 1
  ring

end Steps.Grid
