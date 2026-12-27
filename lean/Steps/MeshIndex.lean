import Mathlib.Analysis.SpecificLimits.Normed

/-! An explicit partition of lengths by consecutive positive integral powers. -/

namespace Steps.Sampling

open Filter
open scoped Classical

noncomputable section


lemma index_exists {r : ℕ} (hr : 0 < r) (m : ℕ) : ∃ j : ℕ, m < (j+1)^r :=
  ⟨m,(Nat.lt_succ_self m).trans_le (Nat.le_self_pow hr.ne' _)⟩

def pIndex (r m : ℕ) := if hr : 0 < r then Nat.find (index_exists hr m) else 0

def Picks (r : ℕ) (a : ℕ → ℕ) := ∀ᶠ j : ℕ in atTop, j^r ≤ a j ∧ a j < (j+1)^r

variable {r m j : ℕ}

lemma pIndex_span (hr : 0 < r) (m : ℕ) :
    (pIndex r m)^r ≤ m ∧ m < (pIndex r m+1)^r := by
  rw [pIndex,dif_pos hr]
  refine ⟨?_,Nat.find_spec (index_exists hr m)⟩
  generalize he : Nat.find (index_exists hr m) = t
  cases t with
  | zero => simp [zero_pow hr.ne']
  | succ n =>
    have hn : n < Nat.find (index_exists hr m) := by omega
    exact not_lt.mp (Nat.find_min (index_exists hr m) hn)

lemma pIndex_of (hr : 0 < r) (hl : j^r ≤ m) (hu : m < (j+1)^r) :
    pIndex r m = j := by
  obtain ⟨ha,hb⟩ := pIndex_span hr m
  rcases lt_trichotomy (pIndex r m) j with h|h|h
  · exact ((not_lt_of_ge ((Nat.pow_le_pow_left h r).trans hl)) hb).elim
  · exact h
  · exact ((not_lt_of_ge ((Nat.pow_le_pow_left h r).trans ha)) hu).elim

lemma pIndex_pow (hr : 0 < r) (j : ℕ) : pIndex r (j^r) = j :=
  pIndex_of hr le_rfl (pow_lt_pow_left₀ (Nat.lt_succ_self _) (Nat.zero_le _) hr.ne')

lemma pIndex_limit (hr : 0 < r) : Tendsto (pIndex r) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n^r)] with m hm
  by_contra! hl
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hl r).trans hm)) (pIndex_span hr m).2

lemma power_limit (hr : 0 < r) : Tendsto (fun j : ℕ => j^r) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_self_pow hr.ne' n) tendsto_id

lemma direct_pick (hr : 0 < r) : Picks r fun j => j^r :=
  Eventually.of_forall fun j => ⟨le_rfl,pow_lt_pow_left₀ (Nat.lt_succ_self j)
    (Nat.zero_le _) hr.ne'⟩


end

end Steps.Sampling
