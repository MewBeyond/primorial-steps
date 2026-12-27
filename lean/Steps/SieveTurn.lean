import Steps.SieveReal
import Steps.CurveAmbient
import Steps.CurveWideCount

/-! A single asymptotic choice of all parameters for translated progressions. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b : ℕ}

set_option exponentiation.threshold 60000

variable {H : ℕ}

lemma broad_top (hm : 0 < m) (hn : 0 < N) (hh : N^12000*H^234 ≤ m^913) :
    H ≤ m^4 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 234 ≠ 0)).mp
  rw [← pow_mul]
  exact ((Nat.le_mul_of_pos_left _ (Nat.pow_pos hn)).trans hh).trans
    (Nat.pow_le_pow_right hm (by decide))

lemma broad_cut (hn : 2 ≤ N) (hm : N ≤ m) (hh : N^12000*H^234 ≤ m^913) :
    H ≤ (m/N)^4 := by
  have hp : 0 < N := by omega
  have hr := Nat.div_pos hm hp
  have ht : m ≤ m/N*N^2 := by
    have h := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (m/N))
    rw [sq,← mul_assoc]
    exact h.le.trans (Nat.mul_le_mul_right _ (by nlinarith))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hp : 0 < N^8)
  apply (Nat.pow_le_pow_iff_left (by decide : 234 ≠ 0)).mp
  calc
    _ = N^1872*H^234 := by ring
    _ ≤ N^12000*H^234 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))
    _ ≤ m^913 := hh
    _ ≤ m^936 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ (m/N*N^2)^936 := Nat.pow_le_pow_left ht _
    _ = _ := by ring


def Enough (L m N : ℕ) :=
  Ready L m N ∧ N^50000 ≤ m ∧ Curve.Equipment L Curve.balanced N ∧ 2^1755 ≤ N

lemma enough (hL : 50000 ≤ L) : ∀ᶠ m : ℕ in atTop, Enough L m (pIndex L m) := by
  have hl : 0 < L := by omega
  filter_upwards [ready hl,(pIndex_limit hl).eventually (Curve.equip L Curve.balanced),
    (pIndex_limit hl).eventually (eventually_ge_atTop (2^1755))]
    with m h₁ h₂ h₃
  exact ⟨h₁,h₁.lower hL,h₂,h₃⟩

lemma Enough.roots (h : Enough L m N) (hb : 0 < b) (hc : a.Coprime b)
    (hz : N^12000*(top m a b)^234 ≤ m^913) :
    (largeRoots m (m/N) a b).card*N ≤ Box.cost L*m :=
  (Curve.wide_count h.2.2.1 h.2.2.2 h.2.1 h.1.2.2.1 hb hc h.1.2.2.2 hz).2

lemma Enough.square (h : Enough L m N) : N^2 ≤ m :=
  (Nat.pow_le_pow_right h.1.pos (by decide : 2 ≤ 50000)).trans h.2.1

end

end Steps.Sieve
