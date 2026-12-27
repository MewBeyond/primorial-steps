import Steps.BoxTau
import Steps.BoxCertificate

/-! Uniform divisor estimates for certificates and for the large-square tail. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

set_option exponentiation.threshold 1024

def Rate (m N : ℕ) := ∀ d : ℕ, 0 < d → d ≤ (m^4)^1000 → d.divisors.card^2 ≤ N

variable {m N d : ℕ}

lemma Rate.terms (hr : Rate m N) (hd : 0 < d) (he : d ≤ m^4) : d.divisors.card^2 ≤ N :=
  hr _ hd (he.trans (Nat.le_self_pow (by decide) _))

lemma Rate.tau (hr : Rate m N) (hd : 0 < d) (he : d ≤ m^4) : d.divisors.card ≤ N :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hr.terms hd he)

lemma Rate.charges (hr : Rate m N) : Charges ((m^4:ℕ):ℤ) N := by
  intro D hd he
  have hu : D.natAbs ≤ (m^4)^1000 := by
    rw [← Int.natCast_natAbs] at he
    exact_mod_cast he
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hr _ (Int.natAbs_pos.mpr hd) hu)

lemma rate_limit (L : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, m ≤ N^(L+1) → Rate m N := by
  let r := (L+1)*4*1000
  obtain ⟨D,hD⟩ := divisor_moment (2*(r+1))
  filter_upwards [eventually_ge_atTop D] with N hN
  intro m hm d hd he
  have hu : d ≤ N^r := by
    refine he.trans ?_
    unfold r
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hm _) _
  have hv := (hD _ hd).trans (Nat.mul_le_mul hN hu)
  rw [pow_mul,← pow_succ'] at hv
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero r)).mp hv


end

end Steps.Box
