import Steps.SieveReciprocal

/-! Removing a prime from the reciprocal-square series. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {p d n b : ℕ}

lemma term_prime (hp : p.Prime) (b n : ℕ) :
    term (p*b) n = if p ∣ n then 0 else term b n := by
  simp only [term,Nat.coprime_mul_iff_right,show n.Coprime p ↔ p.Coprime n from Nat.coprime_comm,
    hp.coprime_iff_not_dvd]
  split_ifs <;> first | rfl | tauto

lemma series_add (hp : p.Prime) (hc : p.Coprime b) :
    series (p*b) = series b * (1-1/(p:ℝ)^2) := by
  let f := fun n => term b n - term (p*b) n
  have hi : Function.Injective (fun n => p*n) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
  have hs : ∀ n ∉ Set.range (fun n => p*n), f n = 0 := by
    intro n hn
    have hd : ¬p ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
    unfold f
    rw [term_prime hp,if_neg hd,sub_self]
  have hd : HasSum f (series b / (p:ℝ)^2) := by
    apply (hi.hasSum_iff hs).mp
    refine ((term_summable b).hasSum.div_const ((p:ℝ)^2)).congr_fun (fun n => ?_)
    simp only [Function.comp_apply,f]
    rw [term_prime hp,if_pos (dvd_mul_right p n),sub_zero]
    by_cases hn : n.Coprime b
    · rw [term,if_pos (show (p*n).Coprime b from Nat.coprime_mul_iff_left.mpr ⟨hc,hn⟩),
        term,if_pos hn,Nat.cast_mul,mul_pow]
      ring
    rw [term,if_neg (show ¬(p*n).Coprime b from fun h => hn (Nat.coprime_mul_iff_left.mp h).2),
      term,if_neg hn,zero_div]
  have he := hd.unique ((term_summable b).hasSum.sub (term_summable (p*b)).hasSum)
  change series b / (p:ℝ)^2 = series b - series (p*b) at he
  rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
  linarith only [he]

lemma series_same (hp : p.Prime) (hd : p ∣ b) : series (p*b) = series b := by
  apply tsum_congr
  intro n
  rw [term_prime hp]
  split
  · next h =>
    have hh : ¬n.Coprime b := by
      intro he
      exact hp.not_dvd_one (he.gcd_eq_one ▸ Nat.dvd_gcd h hd)
    simp [term,hh]
  rfl


end

end Steps.Sieve
