import Steps.FirstPrime

/-! Two candidates and a unique minimizer at every threshold. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


lemma near_prime {n : ℕ} (hn : 512 ≤ n) (h : RootGap n) :
    10 * firstPrime n ≤ 13*n := by
  have he := (root_logs hn).2
  have hm := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 22/25 * Real.sqrt n)
  have hs := Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))
  unfold RootGap at h
  have hu : 10 * (firstPrime n:ℝ) ≤ 13*n := by
    linarith only [hm,hs,h,Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast hu

lemma no_square_prime {p : ℕ} (hp : p.Prime) : ¬(p^2).Prime := by
  rw [sq]
  exact Nat.not_prime_mul hp.ne_one hp.ne_one

lemma square_separation (hg : AnalyticGaps) {p : ℕ} (hp : p.Prime)
    (hb : 2^32 ≤ p^2) : rate (p^2) ≠ rate (firstPrime (p^2)) := by
  let u := (2*p^2+2)/3
  have hu : 512 ≤ u := by unfold u;omega
  have hv : 512 ≤ p^2 := by omega
  have hl := near_prime hu (hg u hu)
  have hq := near_prime hv (hg _ hv)
  have h₁ := (first_spec u).1
  have h₂ := (first_spec (p^2)).1
  have h₃ : 2 < p := by nlinarith
  have h₄ : 2*p ≤ p^2 := by nlinarith
  exact no_tie hp (first_spec _).2 (first_spec u).2 h₃ (by unfold u at *;omega)
    (by unfold u at *;omega) h₂ (by unfold u at *;omega)

lemma distinct_choices (hc : ComputedGaps) (hg : AnalyticGaps) {t : ℕ} (ht : 2 ≤ t) :
    rate (firstPrime t) ≠ rate (rootPrime t ^ 2) := by
  obtain ⟨hr,hp⟩ := root_spec t
  have hn : rootPrime t ^ 2 ≠ firstPrime t := fun he =>
    no_square_prime hp (he.symm ▸ (first_spec t).2)
  by_cases hu : t ≤ 4 * 10^18
  · exact (first_to_limit hc ht hu).2 _ hr hn |>.ne
  rcases lt_or_gt_of_ne hn with hh | hh
  · have he := first_at hr hh.le
    rw [← he]
    exact Ne.symm (square_separation hg hp (by omega))
  exact (prime_beats_later (first_spec t).2 hh).ne

lemma exclude_others (hc : ComputedGaps) (hg : AnalyticGaps) {t b : ℕ} (ht : 2 ≤ t)
    (hb : t ≤ b) (hne : b ≠ firstPrime t) (hs : ¬PrimeSquare b) :
    rate (firstPrime t) < rate b := by
  by_cases hu : t ≤ 4 * 10^18
  · exact (first_to_limit hc ht hu).2 b hb hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hn : ¬ b.Prime := fun hp => h.not_ge (first_le hb hp)
    have he := first_at hb h.le
    rw [← he]
    exact beat_root_log (by omega) hn hs (first_spec b).2 (first_spec b).1 (hg b (by omega))
  exact prime_beats_later (first_spec t).2 h

lemma later_square {t b : ℕ} (hb : t ≤ b) (hs : PrimeSquare b) (hne : b ≠ rootPrime t^2) :
    rate (rootPrime t ^ 2) < rate b := by
  obtain ⟨p,hp,rfl⟩ := hs
  have h := root_le hb hp
  exact square_increasing (root_spec t).2 hp (lt_of_le_of_ne h (fun he =>
    hne (congrArg (· ^ 2) he.symm)))

noncomputable def chooseStep (t : ℕ) : ℕ :=
  if rate (firstPrime t) < rate (rootPrime t ^ 2) then firstPrime t else rootPrime t ^ 2

theorem unique_step (hc : ComputedGaps) (hg : AnalyticGaps) {t : ℕ} (ht : 2 ≤ t) :
    Winner t (chooseStep t) := by
  unfold chooseStep
  split
  · rename_i hl
    refine ⟨(first_spec t).1,fun b hb hn => ?_⟩
    by_cases hs : PrimeSquare b
    · by_cases he : b = rootPrime t ^ 2
      · rwa [he]
      exact hl.trans (later_square hb hs he)
    exact exclude_others hc hg ht hb hn hs
  rename_i hn
  have hl := lt_of_le_of_ne (le_of_not_gt hn) (distinct_choices hc hg ht).symm
  refine ⟨(root_spec t).1,fun b hb he => ?_⟩
  by_cases hs : PrimeSquare b
  · exact later_square hb hs he
  by_cases hh : b = firstPrime t
  · rwa [hh]
  exact hl.trans (exclude_others hc hg ht hb hh hs)

theorem selected {t c : ℕ} (ht : 2 ≤ t) (hw : Winner t c)
    (law : ∀ b : ℕ, t ≤ b → Law b) :
    ∃ (v : ℕ) (ρ ε : ℝ), Plan (above t) v ρ ε ∧ Classification (above t) v ρ ε ∧
      leaders (above t) v ρ = {c} ∧ ρ = rate c := by
  have hh : ∀ b : ℕ, 0 < b → b ∈ above t → Law b := fun b _ h => law b h
  obtain ⟨v,ρ,ε,plan,cl⟩ := any_set (A := above t) ⟨t,by omega,show t ≤ t from le_rfl⟩ hh
  have he : leaders (above t) v ρ = {c} := by
    ext b
    rw [global_leaders plan hh,winner_iff ht hw,mem_singleton]
  exact ⟨v,ρ,ε,plan,cl,he,(leader_mem.mp (show c ∈ leaders (above t) v ρ by simp [he])).2.symm⟩

end Steps.Slope
