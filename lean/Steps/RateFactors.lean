import Steps.HarmonicMod
import Steps.UnitNumber

/-! The quotient of an integer by its totient remembers every prime divisor. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

def MatchRatio (s t : Finset ℕ) : Prop :=
  (∏ p ∈ s,p) * (∏ p ∈ t,(p-1)) = (∏ p ∈ t,p) * (∏ p ∈ s,(p-1))

lemma MatchRatio.symm {s t : Finset ℕ} (h : MatchRatio s t) : MatchRatio t s :=
  Eq.symm h

lemma MatchRatio.top {s t : Finset ℕ} {p : ℕ} (h : MatchRatio s t)
    (hs : ∀ i ∈ s, i.Prime ∧ i ≤ p) (ht : ∀ i ∈ t, i.Prime)
    (hp : p ∈ s) : p ∈ t := by
  have hpr := (hs p hp).1
  have hd : p ∣ (∏ i ∈ t,i)*(∏ i ∈ s,(i-1)) := by
    rw [← show _ = _ from h]
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ hp) _
  rcases hpr.dvd_mul.mp hd with hd|hd
  · obtain ⟨q,hq,hq'⟩ := (hpr.prime.dvd_finset_prod_iff (fun i => i)).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hpr (ht q hq)).mp hq']
  obtain ⟨q,hq,hd'⟩ := (hpr.prime.dvd_finset_prod_iff (fun i => i-1)).mp hd
  have hl := (hs q hq).1.two_le
  have hu := (hs q hq).2
  have := Nat.le_of_dvd (by omega : 0 < q-1) hd'
  omega

lemma MatchRatio.erase {s t : Finset ℕ} {p : ℕ} (h : MatchRatio s t)
    (hp : 2 ≤ p) (hs : p ∈ s) (ht : p ∈ t) : MatchRatio (s.erase p) (t.erase p) := by
  unfold MatchRatio at *
  rw [← mul_prod_erase _ (fun i => i) hs,← mul_prod_erase _ (fun i => i) ht,
      ← mul_prod_erase _ (fun i => i-1) hs,← mul_prod_erase _ (fun i => i-1) ht] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p*(p-1) by
    exact Nat.mul_pos (by omega) (by omega))
  convert h using 1 <;> ring

lemma MatchRatio.ext {s t : Finset ℕ} (h : MatchRatio s t)
    (hs : ∀ i ∈ s, i.Prime) (ht : ∀ i ∈ t, i.Prime)
    (n : ℕ) (h₁ : ∀ i ∈ s, i ≤ n) (h₂ : ∀ i ∈ t, i ≤ n) : s = t := by
  induction n generalizing s t with
  | zero =>
    ext i
    exact iff_of_false (fun hi => (hs i hi).pos.not_ge (h₁ i hi))
      (fun hi => (ht i hi).pos.not_ge (h₂ i hi))
  | succ n ih =>
    have hh : n+1 ∈ s ↔ n+1 ∈ t :=
      ⟨h.top (fun i hi => ⟨hs i hi,h₁ i hi⟩) ht,
       h.symm.top (fun i hi => ⟨ht i hi,h₂ i hi⟩) hs⟩
    have hm : MatchRatio (s.erase (n+1)) (t.erase (n+1)) := by
      by_cases he : n+1 ∈ s
      · exact h.erase (hs _ he).two_le he (hh.mp he)
      rw [erase_eq_of_notMem he,erase_eq_of_notMem (mt hh.mpr he)]
      exact h
    have he := ih hm (fun i hi => hs i (mem_erase.mp hi).2)
      (fun i hi => ht i (mem_erase.mp hi).2)
      (fun i hi => by obtain ⟨hn,hi⟩ := mem_erase.mp hi;have := h₁ i hi;omega)
      (fun i hi => by obtain ⟨hn,hi⟩ := mem_erase.mp hi;have := h₂ i hi;omega)
    ext i
    by_cases hi : i = n+1
    · rwa [hi]
    have := Finset.ext_iff.mp he i
    simpa only [mem_erase,ne_eq,hi,not_false_eq_true,true_and] using this

end Steps.Slope
