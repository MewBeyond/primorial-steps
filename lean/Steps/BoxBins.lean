import Steps.BoxGrain
import Steps.BoxEndpoints

/-! After restricting to either end, a further subdivision suffices for cubic interpolation. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b U V W X Z K z i j : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

def bins (P N : ℕ) := P*N^4

lemma grain_square (s : Scale m N B) (hb : 0 < b) : (grain N b)^2 ≤ N^5*b := by
  have hs : 1 ≤ b.sqrt := Nat.le_sqrt.mpr (by omega)
  have hx : (b.sqrt+1)^2 ≤ 4*b := by
    calc
      _ ≤ (2*b.sqrt)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 4*(b.sqrt*b.sqrt) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le b)
  calc
    _ = (b.sqrt+1)^2*N^4 := by unfold grain;ring
    _ ≤ N*b*N^4 := Nat.mul_le_mul_right _
      (hx.trans (Nat.mul_le_mul_right _ (le_trans (by decide) s.ten)))
    _ = _ := by ring

lemma grain_cubic {d : ℕ} (s : Scale m N B) (hb : 0 < b) (hp : 0 < P)
    (hd : b ≤ (P*N^2)^3) (h : d*bins P N < grain N b) : d^3 < b := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  refine Nat.lt_of_mul_lt_mul_right (a:=bins P N^6) ?_
  calc
    _ = (d*bins P N)^6 := by ring
    _ < (grain N b)^6 := (Nat.pow_lt_pow_iff_left (by decide : 6 ≠ 0)).mpr h
    _ = ((grain N b)^2)^2*(grain N b)^2 := by ring
    _ ≤ (N^5*b)^2*(N^11*P^3) := Nat.mul_le_mul (Nat.pow_le_pow_left (grain_square s hb) _)
      (grain_high s hb hd)
    _ = b^2*(P^3*N^21) := by ring
    _ ≤ b^2*(P^6*N^24) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_right hp (by decide)) (Nat.pow_le_pow_right s.start (by decide)))
    _ = _ := by unfold bins;ring

lemma bin_size {g d e : ℕ} (hg : 0 < g) (h : d*K/g = e*K/g) :
    (d-e)*K < g := by
  have hv := (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_of_le h.le)
  have hx := Nat.div_mul_le_self (e*K) g
  rw [Nat.succ_mul] at hv
  rw [Nat.sub_mul]
  omega

lemma Tight.mono (h : Tight m N P a b Z) (hU : U ≤ Z) : Tight m N P a b U := by
  exact ⟨(Nat.mul_le_mul_right _ hU).trans h.1,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU _))).trans h.2.1,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU)).trans h.2.2⟩


end

end Steps.Box
