import Steps.Covering

/-! The total gcd bound for a binary choice in every prime coordinate. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical

def agree (A B : Finset ℕ) (p : ℕ) := if p ∈ A ↔ p ∈ B then 2 else 1

lemma agree_sum (s A : Finset ℕ) :
    ∑ B ∈ s.powerset, ∏ p ∈ s, agree A B p = 3^s.card := by
  let f (p : ℕ) := if p ∈ A then 2 else 1
  let g (p : ℕ) := if p ∈ A then 1 else 2
  have he (p : ℕ) : f p+g p=3 := by unfold f g;split <;> decide
  rw [show 3^s.card = ∏ p ∈ s, (f p+g p) by simp only [he,prod_const],Finset.prod_add]
  refine sum_congr rfl fun B hB => ?_
  have hs := mem_powerset.mp hB
  rw [← prod_sdiff hs,mul_comm (∏ p ∈ s \ B, agree A B p)]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    simp [agree,f,hp]
  refine prod_congr rfl fun p hp => ?_
  have hv := (mem_sdiff.mp hp).2
  by_cases hx : p ∈ A <;> simp [agree,g,hv,hx]

lemma diff_product {s A B : Finset ℕ} {q g : ℕ} (hq : 0 < q) (hd : g ∣ q)
    (hp : ∀ p ∈ s, p.Prime ∧ p ∣ q)
    (hx : ∀ p ∈ s, p ∣ g → (p ∈ A ↔ p ∈ B)) :
    2^s.card*g ≤ (∏ p ∈ s, agree A B p)*q := by
  let T := s.filter (fun p => ¬(p ∈ A ↔ p ∈ B))
  have ht : (∏ p ∈ T, p) ∣ q/g := by
    have hu : (∏ p ∈ T, p)^1 ∣ q/g := by
      apply power_product (fun p h => (hp p (mem_filter.mp h).1).1)
      intro p h
      rw [pow_one]
      obtain ⟨hs,hh⟩ := mem_filter.mp h
      obtain ⟨h₁,h₂⟩ := hp p hs
      rw [← Nat.mul_div_cancel' hd] at h₂
      exact (h₁.dvd_mul.mp h₂).resolve_left (fun hv => hh (hx p hs hv))
    simpa using hu
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hd hq
  have he : 2^s.card ≤ (∏ p ∈ s, agree A B p)*(∏ p ∈ T, p) := by
    unfold T
    rw [prod_filter,← prod_mul_distrib,← prod_const]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p h => ?_
    by_cases ha : p ∈ A ↔ p ∈ B
    · simp [agree,ha]
    simpa [agree,ha] using (hp p h).1.two_le
  have hb := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hq hd) hg) ht
  refine (Nat.mul_le_mul_right g (he.trans (Nat.mul_le_mul_left _ hb))).trans_eq ?_
  rw [mul_assoc,Nat.div_mul_cancel hd]

end Steps.Grid
