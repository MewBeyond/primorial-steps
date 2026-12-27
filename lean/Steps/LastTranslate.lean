import Steps.Multiplier

/-! The translate is chosen after the multiplier. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial

variable {f : ℤ[X]} {U P H v r : ℕ}

lemma translate (hp : 0 < P) (he : U*v ≡ 1 [MOD P]) (r : ℕ) :
    ∃ y : ℕ, r+U*(y+1) ≡ 0 [MOD P] := by
  have hc := Nat.coprime_of_mul_modEq_one v he
  obtain ⟨y,_,hy⟩ := solve_linear hp hc.isCoprime (-((r:ℤ)+U))
  refine ⟨y,Int.natCast_modEq_iff.mp ?_⟩
  push_cast
  rw [show (r:ℤ)+U*(y+1) = (r+↑U)+↑U*y by ring]
  simpa only [add_neg_cancel] using hy.add_left (r+↑U)

lemma combine (hp : 0 < P) (hu : 0 < U) (he : U*v ≡ 1 [MOD P])
    (hr : r < U) (h₀ : Root f U r) (hh : H ≤ P)
    (ht : ∀ y : ℕ, ∃ a : ℕ, Root f P a ∧ H*((y+v*a)%P) < 6*P) :
    ∃ x : ℕ, Root f (U*P) x ∧ U ≤ x ∧ x < U*(P+1) ∧ H*x < 8*(U*P) := by
  obtain ⟨y,hy⟩ := translate hp he r
  obtain ⟨a,ha,hb⟩ := ht y
  let j := (y+v*a)%P
  have hl : j < P := Nat.mod_lt _ hp
  have h₁ : r+U*(j+1) ≡ r [MOD U] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right U (j+1))).add_left r
  have h₂ : r+U*(j+1) ≡ a [MOD P] := by
    refine ((((Nat.mod_modEq (y+v*a) P).add_right 1).mul_left U).add_left r).trans ?_
    rw [show r+U*(y+v*a+1) = (r+U*(y+1))+U*v*a by ring]
    simpa using hy.add (he.mul_right a)
  refine ⟨r+U*(j+1),(Nat.coprime_of_mul_modEq_one v he).mul_dvd_of_dvd_of_dvd
    (root_move h₀ h₁) (root_move ha h₂),by nlinarith,?_,?_⟩
  · nlinarith only [hr,Nat.mul_le_mul_left U (show j+1 ≤ P from hl)]
  change H*j < _ at hb
  have hi := Nat.mul_le_mul hh hr.le
  nlinarith only [hi,Nat.mul_le_mul_right U hh,Nat.mul_lt_mul_of_pos_right hb hu]

end Steps.Grid
