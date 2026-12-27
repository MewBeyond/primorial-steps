import Steps.CurveThreeGrids
import Steps.CurveTallScale
import Steps.BoxPrices

/-! Fixed lower cutoffs for one frame. No determinant of constant but large rank is expanded. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N b Q P U V L a : ℕ} {F : Frame}

set_option exponentiation.threshold 60000

structure Equipment (L : ℕ) (F : Frame) (N : ℕ) : Prop where
  ten : Nat.factorial 10 ≤ N
  rank : F.size ≤ N
  factor : F.size.factorial ≤ N
  count : F.count ≤ 21*N
  supply : 2^((L+1)*4*F.price+1) ≤ N

theorem equip (L : ℕ) (F : Frame) : ∀ᶠ N in atTop, Equipment L F N := by
  filter_upwards [eventually_ge_atTop (Nat.factorial 10),eventually_ge_atTop F.size,
    eventually_ge_atTop F.size.factorial,eventually_ge_atTop F.count,
    eventually_ge_atTop (2^((L+1)*4*F.price+1))] with N h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄.trans (Nat.le_mul_of_pos_left _ (by decide)),h₅⟩

lemma Equipment.high (h : Equipment L F N) : 1 < N := lt_of_lt_of_le (by decide) h.ten

lemma Equipment.large (h : Equipment L F N) : 10 ≤ N := le_trans (by decide) h.ten

lemma Equipment.ready (h : Equipment L F N) (hm : N ≤ m) (hu : m ≤ N^(L+1))
    (hq : N ≤ Q) : Ready F (m^4) Q N :=
  ⟨(h.rank.trans hm).trans (Nat.le_self_pow (by decide) _),h.high.le,h.count,
    h.high.le.trans hq,supply_large h.high hq hu h.supply⟩

lemma four_options (hr : Rate m N) (hb : 0 < b) (ht : b ≤ m^4) :
    4^b.primeFactors.card ≤ N :=
  (Nat.pow_le_pow_left (by decide : 4 ≤ 5) _).trans (hr.prices hb ht)

end

end Steps.Curve
