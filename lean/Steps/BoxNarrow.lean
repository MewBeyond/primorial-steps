import Steps.BoxGrain

/-! Both error terms are small on a window enlarged according to the square root of the step. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma narrow_tight (s : Scale m N B) (hs : Margin m N B) (hh : Height m N B a b)
    (hl : P ≤ B) (hb : 0 < b) (hd : b ≤ (P*N^2)^3) :
    Tight m N P a b (P*grain N b*N) := by
  let K := grain N b
  have h₁ : K^2 ≤ N^11*P^3 := grain_high s hb hd
  have hn : 32 ≤ N := le_trans (by decide) s.big
  refine tight_of s hh (grain_length s hs hl hb hd) ?_ ?_
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = 24^2*B^4*(K^2)^3*N^14 := by unfold K;ring
      _ ≤ N^2*B^4*(N^11*P^3)^3*N^14 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left h₁ _))
      _ = N^49*B^4*P^7*P^2 := by ring
      _ ≤ N^49*B^4*B^7*P^2 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
      _ = N^49*B^11*P^2 := by ring
      _ ≤ m^2*P^2 := Nat.mul_le_mul_right _ (s.save hs (by decide) (by decide)).le
      _ = _ := by ring
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = 32^2*b^2*K^2*N^6 := by unfold K;ring
      _ ≤ N^2*((P*N^2)^3)^2*(N^11*P^3)*N^6 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hn _)
          (Nat.pow_le_pow_left hd _)) h₁)
      _ = N^31*P^7*P^2 := by ring
      _ ≤ N^31*B^7*P^2 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
      _ ≤ m^2*P^2 := Nat.mul_le_mul_right _ (s.save hs (by decide) (by decide)).le
      _ = _ := by ring


end

end Steps.Box
