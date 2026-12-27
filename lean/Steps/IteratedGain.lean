import Steps.PolynomialMove

/-! Rational exponents after arbitrarily many steps. -/

namespace Steps.Lifting

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors

noncomputable def index (k : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,1)
  | n+1, d =>
    let z := index k n (k*d*(d-1))
    (z.2*(k*d)+z.1,z.2*(k*d))

lemma next_cost {d m a b k : ℕ} (h : m ≤ d) :
    k*m*(b*(k*d)+a) ≤ (a+k*m*b)*(k*d) := by
  have hc := Nat.mul_le_mul_right a (Nat.mul_le_mul_left k h)
  nlinarith only [hc]

theorem iterated {k m d : ℕ} (n a : ℕ) {F : ℤ[X]} (hk : 2 ≤ k) (hm : 0 < m)
    (hd : 2 ≤ F.natDegree) (hb : F.natDegree ≤ d) (hf : Reduced F) :
    Stream k (index k n d).1 (index k n d).2 (absolute F) (fun t => t ≡ a [MOD m]) := by
  induction n generalizing F a m d with
  | zero => exact stream_base a hk hm hd hf
  | succ n ih =>
    obtain ⟨W,hw,hw',h₁,c,M,hM,h₂⟩ := polynomial_move a hk hm hd hb hf
    have hg := ih c hM hw hw' h₁
    have h' : 0 < d := by omega
    exact h₂.transfer (by omega) (show 0 < k*d by positivity) (next_cost hb) hg

theorem divisors {k m : ℕ} (n a : ℕ) {F : ℤ[X]} (hk : 2 ≤ k) (hm : 0 < m)
    (hd : 2 ≤ F.natDegree) (hf : Reduced F) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℕ, ∃ x D : ℕ, T < x ∧ x ≡ a [MOD m] ∧
      F.eval (x:ℤ) ≠ 0 ∧ (D:ℤ)^k ∣ F.eval (x:ℤ) ∧
      Grid.gain c x*(x:ℝ)^(index k n F.natDegree).1 ≤
      ((D:ℝ)^k)^(index k n F.natDegree).2 := by
  simpa only [absolute,Int.natAbs_ne_zero,← Int.natCast_dvd_natCast,Int.dvd_natAbs,
    Nat.cast_pow] using (iterated n a hk hm hd le_rfl hf).enhance

end Steps.Lifting
