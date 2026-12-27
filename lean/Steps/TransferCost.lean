import Steps.ValueTransfer

/-! Gains can be propagated without taking real powers or rounding exponents. -/

namespace Steps.Lifting

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors

lemma raise_cost {n t u E W x B R k b M D J L : ℕ}
    (ht : 0 < t) (hl : 0 < L) (hx : x ≤ B*t^J) (hs : J*u ≤ E*L)
    (hg : 2^n*t^E ≤ W*(R^k)^b) (hd : R ≤ M*D) :
    2^n*x^u ≤ B^u*W^L*(M^k)^(b*L)*(D^k)^(b*L) := by
  calc
    2^n*x^u ≤ 2^n*(B*t^J)^u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
    _ = B^u*(2^n*t^(J*u)) := by rw [mul_pow,pow_mul t J];ring
    _ ≤ B^u*((2^n)^L*t^(E*L)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.le_pow hl) (Nat.pow_le_pow_right ht hs))
    _ = B^u*(2^n*t^E)^L := by rw [mul_pow,pow_mul t E]
    _ ≤ B^u*(W*((M*D)^k)^b)^L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (hg.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hd _) _))) _)
    _ = _ := by simp only [mul_pow,pow_mul];ring

theorem Move.transfer {k J A a b u L : ℕ} {F G : ℕ → ℕ} {co ci : ℕ → Prop}
    (h : Move k J A F G co ci) (hk : 0 < k) (hl : 0 < L) (he : J*u ≤ (a+A*b)*L)
    (hg : Stream k a b G ci) : Stream k u (b*L) F co := by
  obtain ⟨B,C,M,hm,h⟩ := h
  obtain ⟨T,H,_,h₀⟩ := hg
  obtain ⟨q,hq⟩ := eventually_atTop.1 h
  refine ⟨1+T*J,B^u*(H*C^b)^L*(M^k)^(b*L),by positivity,?_⟩
  filter_upwards [h₀,eventually_ge_atTop (q+B+1)] with n hn hn'
  obtain ⟨t,D,ht,hc,_,hd,hg⟩ := hn
  have ht' := ht.big
  obtain ⟨x,R,hx,hf,hl',hu,ha,hb⟩ := hq t (by omega) hc
  have hv : (R*D)^k ∣ M^k*F x := by
    rw [mul_pow]
    exact ((Nat.mul_dvd_mul (dvd_refl _) hd).trans hb).trans
      (Nat.mul_dvd_mul (dvd_pow_self _ hk.ne') (dvd_refl _))
  obtain ⟨d,hd',hr⟩ := Spacing.Mark.trim_power hm hv
  exact ⟨x,d,ht.resize (by omega) (by omega) hl' hu,hx,hf,hd',
    raise_cost (by omega) hl hu he (mark_cost hg ha) hr⟩

end Steps.Lifting
