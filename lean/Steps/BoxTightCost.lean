import Steps.BoxTight

/-! Unscaled numerical tests which imply the collinearity conditions. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 1024

lemma tight_core {K : ℕ} (hn : 0 < N) (hh : Height m N B a b)
    (hK : K*N^2 ≤ m) (h₁ : 24*B^2*K^3*N^7 ≤ m*P)
    (h₂ : 32*b*K*N^3 ≤ m*P) : Tight m N P a b (P*K*N) := by
  have ht : top m a b ≤ m^3*B^2 :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos hn)).trans hh
  refine ⟨?_,?_,?_⟩
  · exact le_trans (le_of_eq (by ring : P*K*N*N = K*N^2*P)) (Nat.mul_le_mul_right _ hK)
  · calc
      _ ≤ 24*(m^3*B^2)*(P*K*N)^3*N^4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht))
      _ = 24*B^2*K^3*N^7*(m^3*P^3) := by ring
      _ ≤ m*P*(m^3*P^3) := Nat.mul_le_mul_right _ h₁
      _ = _ := by ring
  · calc
      _ = 32*b*K*N^3*(m*P) := by ring
      _ ≤ m*P*(m*P) := Nat.mul_le_mul_right _ h₂
      _ = _ := by ring

lemma tight_of {K : ℕ} (s : Scale m N B) (hh : Height m N B a b)
    (hK : K*N^2 ≤ m) (h₁ : 24*B^2*K^3*N^7 ≤ m*P)
    (h₂ : 32*b*K*N^3 ≤ m*P) : Tight m N P a b (P*K*N) :=
  tight_core s.start hh hK h₁ h₂

lemma medium_tight (s : Scale m N B) (hs : Margin m N B) (hh : Height m N B a b)
    (hp : 0 < P) (hl : P ≤ B) (hd : b ≤ N^23*P^2*B^4) :
    Tight m N P a b (P*N^2) := by
  have hn : 32 ≤ N := le_trans (by decide) s.big
  rw [pow_two,← mul_assoc]
  refine tight_of s hh ?_ ?_ ?_
  · rw [← pow_succ']
    exact (Nat.pow_le_pow_right s.start (by decide : 3 ≤ 500)).trans s.2.2.1
  · calc
      _ ≤ N*B^2*N^3*N^7 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      _ = N^11*B^2 := by ring
      _ ≤ m*P := (s.half hs (by decide) (by decide)).le.trans (Nat.le_mul_of_pos_right _ hp)
  · calc
      _ ≤ N*(N^23*P^2*B^4)*N*N^3 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hd))
      _ = N^28*P*B^4*P := by ring
      _ ≤ N^28*B*B^4*P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hl))
      _ = N^28*B^5*P := by ring
      _ ≤ m*P := Nat.mul_le_mul_right _ (s.half hs (by decide) (by decide)).le


end

end Steps.Box
