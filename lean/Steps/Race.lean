import Steps.Choice
import Steps.PrimeInput

/-! The first reversal. With all reduced differences at least four,
    the unique winning reduced difference is five. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def above (t : ℕ) := {b : ℕ | t ≤ b}

theorem table {b : ℕ} (hl : 3 ≤ b) (hu : b < 16) :
    (b = 3 ∧ rate b = 9/4 ∧ phi b = 2) ∨
    (b = 5 ∧ rate b = 125/48 ∧ phi b = 4) ∨
    (b ≠ 3 ∧ b ≠ 5 ∧ 8/3 ≤ rate b) := by
  have h : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : units 3 = {1,2} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]
  · have h : units 4 = {1,3} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]
  · have h : units 5 = {1,2,3,4} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]
  · have h : units 6 = {1,5} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]
  · have h : units 7 = {1,2,3,4,5,6} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]
  · have h : units 8 = {1,3,5,7} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]
  · have h : units 9 = {1,2,4,5,7,8} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]
  · have h : units 10 = {1,3,7,9} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]
  · have h : units 11 = {1,2,3,4,5,6,7,8,9,10} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]
  · have h : units 12 = {1,5,7,11} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]
  · have h : units 13 = {1,2,3,4,5,6,7,8,9,10,11,12} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]
  · have h : units 14 = {1,3,5,9,11,13} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]
  · have h : units 15 = {1,2,4,7,8,11,13,14} := by decide +kernel
    rw [rate,phi,h]
    norm_num [Finset.sum_insert]

lemma enough : (8:ℝ)/3 < ceilingRate 2 := by
  unfold ceilingRate
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast
  linarith only [Real.log_two_gt_d9]

lemma third_plan : Plan (above 3) 2 (9/4) (1/12) := by
  have h₃ : rate 3 = 9/4 := by
    rcases table (b := 3) (by decide) (by decide) with h | h | h
    · exact h.2.1
    · omega
    · omega
  have hh : 3 ∈ candidates (above 3) 2 :=
    candidate.mpr ⟨by decide,by decide,show 3 ≤ 3 from le_rfl⟩
  refine ⟨by decide,by norm_num,by linarith only [enough],⟨3,leader_mem.mpr ⟨hh,h₃⟩⟩,?_⟩
  intro b hb
  obtain ⟨hu,_,hl⟩ := candidate.mp hb
  rcases table hl hu with h | h | h
  · exact .inl ⟨h.2.1,by rw [h.2.2]; norm_num⟩
  · exact .inr (by linarith only [h.2.1])
  exact .inr (by linarith only [h.2.2])

lemma fourth_plan : Plan (above 4) 2 (125/48) (1/64) := by
  have h₅ : rate 5 = 125/48 := by
    rcases table (b := 5) (by decide) (by decide) with h | h | h
    · omega
    · exact h.2.1
    · omega
  have hh : 5 ∈ candidates (above 4) 2 :=
    candidate.mpr ⟨by decide,by decide,show 4 ≤ 5 by decide⟩
  refine ⟨by decide,by norm_num,by linarith only [enough],⟨5,leader_mem.mpr ⟨hh,h₅⟩⟩,?_⟩
  intro b hb
  obtain ⟨hu,_,hl⟩ := candidate.mp hb
  change 4 ≤ b at hl
  rcases table (b := b) (by omega) hu with h | h | h
  · omega
  · exact .inl ⟨h.2.1,by rw [h.2.2]; norm_num⟩
  exact .inr (by linarith only [h.2.2])

lemma unique_leader {A : Set ℕ} {v t : ℕ} {ρ ε : ℝ} (p : Plan A v ρ ε)
    (h : ∀ b ∈ candidates A v, rate b = ρ → b = t) : leaders A v ρ = {t} := by
  obtain ⟨u,hu⟩ := p.2.2.2.1
  have hs (b : ℕ) (hb : b ∈ leaders A v ρ) : b = t :=
    h b (leader_mem.mp hb).1 (leader_mem.mp hb).2
  ext b
  rw [mem_singleton]
  exact ⟨hs b,fun he => (he.trans (hs u hu).symm).symm ▸ hu⟩

theorem third : leaders (above 3) 2 (9/4) = {3} := by
  apply unique_leader third_plan
  intro b hb he
  obtain ⟨hu,_,hl⟩ := candidate.mp hb
  rcases table hl hu with h | h | h
  · exact h.1
  · linarith only [he,h.2.1]
  linarith only [he,h.2.2]

theorem fourth : leaders (above 4) 2 (125/48) = {5} := by
  apply unique_leader fourth_plan
  intro b hb he
  obtain ⟨hu,_,hl⟩ := candidate.mp hb
  change 4 ≤ b at hl
  rcases table (b := b) (by omega) hu with h | h | h
  · omega
  · exact h.1
  linarith only [he,h.2.2]

theorem reversal (p : ∀ b : ℕ, 3 ≤ b → b < 16 → Law b) :
    Classification (above 3) 2 (9/4) (1/12) ∧ leaders (above 3) 2 (9/4) = {3} ∧
    Classification (above 4) 2 (125/48) (1/64) ∧ leaders (above 4) 2 (125/48) = {5} := by
  refine ⟨classification third_plan ?_,third,classification fourth_plan ?_,fourth⟩
  · exact fun b hb => p b (candidate.mp hb).2.2 (candidate.mp hb).1
  intro b hb
  have h : 4 ≤ b := (candidate.mp hb).2.2
  exact p b (by omega) (candidate.mp hb).1

end Steps.Slope
