import Steps.CurveBroad
import Steps.BoxPieces

/-! A square-root number of bins suffices for cubic interpolation at either end. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

def rounds (P : ℕ) := P.sqrt+1
def groups (P N : ℕ) := rounds P*N^4

lemma rounds_gt (P : ℕ) : P < rounds P^2 := by rw [pow_two];exact Nat.lt_succ_sqrt P
lemma rounds_pos (P : ℕ) : 0 < rounds P := Nat.succ_pos _

lemma rounds_le (hp : 0 < P) : rounds P ≤ 2*P := by
  have := Nat.sqrt_le_self P
  unfold rounds
  omega

lemma rounds_sq (hp : 0 < P) : rounds P^2 ≤ 4*P := by
  have hs : 1 ≤ P.sqrt := Nat.le_sqrt.mpr (by omega)
  calc
    _ ≤ (2*P.sqrt)^2 := Nat.pow_le_pow_left (by unfold rounds;omega) _
    _ = 4*(P.sqrt*P.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le P)

lemma short_thirds (s : Broad m N B) (hb : 0 < b)
    (hd : b ≤ (P*N^2)^3) (h : d*groups P N < grain N b) : d^3 < b := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=groups P N^6) ?_
  calc
    _ = (d*groups P N)^6 := by ring
    _ < (grain N b)^6 := (Nat.pow_lt_pow_iff_left (by decide : 6 ≠ 0)).mpr h
    _ = ((grain N b)^2)^2*(grain N b)^2 := by ring
    _ ≤ (N^5*b)^2*(N^11*P^3) := Nat.mul_le_mul (Nat.pow_le_pow_left (grain_square s.unit hb) _)
      (grain_high s.unit hb hd)
    _ = b^2*(P^3*N^21) := by ring
    _ ≤ b^2*((rounds P^2)^3*N^24) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left (rounds_gt P).le _)
        (Nat.pow_le_pow_right s.start (by decide)))
    _ = _ := by unfold groups;ring

lemma short_budget (s : Broad m N B) (hl : P ≤ B) (hp : 0 < P)
    (hd : b ≤ (P*N^2)^3) :
    (groups P N*N)*N^2 ≤ m ∧
    24*B^2*(groups P N*N)^3*N^7 ≤ m*P ∧ 32*b*(groups P N*N)*N^3 ≤ m*P := by
  have hn : 36864 ≤ N := le_trans (by decide) s.big
  have hq : 2 ≤ N := by omega
  have hv : 4096 ≤ N := by omega
  refine ⟨?_,?_,?_⟩
  · calc
      _ = rounds P*N^7 := by unfold groups;ring
      _ ≤ N*B*N^7 := Nat.mul_le_mul_right _ ((rounds_le hp).trans (Nat.mul_le_mul hq hl))
      _ = N^8*B^1 := by ring
      _ ≤ m := (s.limit (by decide) (by decide)).le
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = 576*B^4*(rounds P^2)^3*N^44 := by unfold groups;ring
      _ ≤ 576*B^4*(4*P)^3*N^44 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rounds_sq hp) _))
      _ = 36864*P*(B^4*N^44*P^2) := by ring
      _ ≤ N*B*(B^4*N^44*P^2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hl)
      _ = N^45*B^5*P^2 := by ring
      _ ≤ m^2*P^2 := Nat.mul_le_mul_right _ (s.reserve (by decide) le_rfl).le
      _ = _ := by ring
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = 1024*b^2*rounds P^2*N^16 := by unfold groups;ring
    _ ≤ 1024*((P*N^2)^3)^2*(4*P)*N^16 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)) (rounds_sq hp))
    _ = 4096*P^5*(N^28*P^2) := by ring
    _ ≤ N*B^5*(N^28*P^2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hv (Nat.pow_le_pow_left hl _))
    _ = N^29*B^5*P^2 := by ring
    _ ≤ m^2*P^2 := Nat.mul_le_mul_right _ (s.reserve (by decide) le_rfl).le
    _ = _ := by ring

end

end Steps.Curve
