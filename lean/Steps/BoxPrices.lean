import Steps.BoxCharge
import Mathlib.NumberTheory.ArithmeticFunction

/-! Five choices per prime cost at most the divisor count of the fourth power. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

set_option exponentiation.threshold 1024

theorem Rate.prices {m N b : ℕ} (hr : Rate m N) (hb : 0 < b) (hd : b ≤ m^4) :
    5^b.primeFactors.card ≤ N := by
  have hm := hb.trans_le hd
  have he := (Nat.pow_le_pow_left hd 4).trans
    (Nat.pow_le_pow_right hm (by decide : 4 ≤ 1000))
  refine le_trans ?_ ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hr _ (Nat.pow_pos hb) he))
  rw [Nat.card_divisors (by positivity : b^4 ≠ 0),Nat.primeFactors_pow b (by decide : 4 ≠ 0),
    ← prod_const]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => ?_)
  obtain ⟨hp,hp',hb'⟩ := Nat.mem_primeFactors.mp hp
  have := hp.factorization_pos_of_dvd hb' hp'
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  omega


end

end Steps.Box
